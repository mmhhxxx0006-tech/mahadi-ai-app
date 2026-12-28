#!/usr/bin/env python3
"""Mahadi Ai Mini App backend for Render (stdlib only, no secrets in code).

Serves the static Mini App (index.html, profile-photo.jpg) and the
Email + Password + OTP auth API the login panel already calls:

    GET  /api/health
    POST /api/auth/otp           {email}
    POST /api/auth/set-password  {email, password, otp}
    POST /api/auth/login         {email, password, otp}
    POST /api/auth/me            {token}
    POST /api/auth/logout        {token}
    POST /api/auth/link-telegram {token, telegram_id}

Safety design (same rules as bot.py):
- Passwords are never stored in plain text: PBKDF2-HMAC-SHA256 + salt.
- OTPs are 6 digits, stored hashed, 10-minute expiry, max 5 tries.
- Session tokens are random, stored hashed, 7-day expiry.
- Generic error messages (no account enumeration); passwords, OTPs and
  tokens are never logged or returned (except a fresh session token).
- OTP delivery: only to the Telegram account linked to the login, and
  only if TELEGRAM_BOT_TOKEN is set in the host's environment (Render
  dashboard -> Environment). The token must never be committed to git.
- First registration: set-password on a new email creates the account
  (email ownership is NOT verified - the email is the account name, as
  in the bot). Changing an existing password always requires a valid
  OTP. Once a Telegram account is linked, login also requires the OTP.

Storage: one JSON file (AUTH_DATA_FILE, default ./accounts.json next to
this file, chmod 600, atomic replace). NOTE: Render's free filesystem
is ephemeral - accounts are lost on redeploy/restart. Durable accounts
need a Render persistent disk (paid) or an external database; point
AUTH_DATA_FILE at the disk mount if one is added.

Binds 0.0.0.0:$PORT (Render sets PORT; default 10000 locally).
"""
import hashlib
import hmac
import json
import os
import re
import secrets
import threading
import time
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BASE = os.path.dirname(os.path.abspath(__file__))
DATA_FILE = os.environ.get("AUTH_DATA_FILE") or os.path.join(BASE, "accounts.json")
# Cross-origin calls (e.g. the GitHub Pages copy of the app) are allowed
# only from this origin; same-origin use needs no CORS at all.
CORS_ORIGIN = os.environ.get(
    "CORS_ORIGIN", "https://mmhhxxx0006-tech.github.io")
MAX_BODY = 16 * 1024
STATIC_FILES = {
    "/": ("index.html", "text/html; charset=utf-8"),
    "/index.html": ("index.html", "text/html; charset=utf-8"),
    "/profile-photo.jpg": ("profile-photo.jpg", "image/jpeg"),
}
EMAIL_RE = re.compile(r"[^@\s]{1,64}@[^@\s]{1,255}\.[^@\s]{2,}")


def norm_email(email):
    email = (email or "").strip().lower()
    return email if EMAIL_RE.fullmatch(email) else ""


def hash_secret(secret, salt_hex):
    return hashlib.pbkdf2_hmac(
        "sha256", secret.encode(), bytes.fromhex(salt_hex), 200000).hex()


class AuthStore:
    """JSON-file account store. All public methods are thread-safe."""

    def __init__(self, path=DATA_FILE):
        self.path = path
        self.lock = threading.Lock()
        self._otp_sent = {}    # email -> [timestamps] (rate limit)
        self._login_fails = {}  # email -> [timestamps] (rate limit)

    # -- persistence -------------------------------------------------
    def _load(self):
        try:
            with open(self.path, encoding="utf-8") as f:
                d = json.load(f)
            return d if isinstance(d, dict) else {}
        except Exception:
            return {}

    def _save(self, d):
        parent = os.path.dirname(os.path.abspath(self.path))
        os.makedirs(parent, exist_ok=True)
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(d, f, ensure_ascii=False)
        os.chmod(tmp, 0o600)
        os.replace(tmp, self.path)
        try:
            os.chmod(self.path, 0o600)
        except Exception:
            pass

    # -- helpers ------------------------------------------------------
    @staticmethod
    def _new_otp(rec):
        code = f"{secrets.randbelow(1000000):06d}"
        salt = secrets.token_hex(16)
        rec["otp"] = {"salt": salt, "hash": hash_secret(code, salt),
                      "exp": time.time() + 600, "tries": 0}
        return code

    @staticmethod
    def _check_otp(rec, code):
        otp = rec.get("otp") or {}
        if not otp or time.time() > otp.get("exp", 0) or otp.get("tries", 0) >= 5:
            return False
        otp["tries"] = otp.get("tries", 0) + 1
        ok = hmac.compare_digest(
            hash_secret(str(code or "").strip(), otp["salt"]), otp["hash"])
        if ok:
            rec.pop("otp", None)
        return ok

    @staticmethod
    def _new_session(rec):
        token = secrets.token_urlsafe(32)
        rec.setdefault("sessions", {})[
            hashlib.sha256(token.encode()).hexdigest()] = time.time() + 7 * 86400
        return token

    def _rate_limited(self, table, key, limit, window):
        now = time.time()
        hits = [t for t in table.get(key, []) if now - t < window]
        table[key] = hits
        return len(hits) >= limit

    # -- API ----------------------------------------------------------
    def request_otp(self, email):
        """Returns (code, telegram_id) for delivery, or (None, None).

        The caller must deliver the code ONLY to that Telegram account
        and must answer the web user generically either way."""
        email = norm_email(email)
        if not email:
            return None, None
        with self.lock:
            if self._rate_limited(self._otp_sent, email, 5, 3600):
                return None, None
            d = self._load()
            rec = d.get(email)
            if not rec or not rec.get("telegram_id"):
                return None, None
            code = self._new_otp(rec)
            self._save(d)
            self._otp_sent.setdefault(email, []).append(time.time())
            return code, int(rec["telegram_id"])

    def set_password(self, email, otp_code, password):
        """New email -> register. Existing account -> OTP required."""
        email = norm_email(email)
        if not email or len(password or "") < 8:
            return False, None
        with self.lock:
            d = self._load()
            rec = d.get(email)
            if rec is None:
                rec = {"email": email, "telegram_id": None,
                       "pw_salt": "", "pw_hash": "",
                       "created": time.strftime("%Y-%m-%d"), "sessions": {}}
                d[email] = rec
            elif not self._check_otp(rec, otp_code):
                self._save(d)  # persist OTP try count
                return False, None
            salt = secrets.token_hex(16)
            rec["pw_salt"] = salt
            rec["pw_hash"] = hash_secret(password, salt)
            rec["sessions"] = {}
            token = self._new_session(rec)
            self._save(d)
            return True, token

    def login(self, email, password, otp_code=""):
        """Password login; OTP also required once Telegram is linked."""
        email = norm_email(email)
        with self.lock:
            if email and self._rate_limited(self._login_fails, email, 10, 900):
                return False, None
            d = self._load()
            rec = d.get(email) if email else None
            ok = bool(rec and rec.get("pw_hash")) and hmac.compare_digest(
                hash_secret(password or "", rec["pw_salt"]), rec["pw_hash"])
            if ok and rec.get("telegram_id"):
                ok = self._check_otp(rec, otp_code)
                self._save(d)  # persist OTP try count / consumption
            if not ok:
                if email:
                    self._login_fails.setdefault(email, []).append(time.time())
                return False, None
            token = self._new_session(rec)
            self._save(d)
            return True, token

    def session_email(self, token):
        if not token:
            return ""
        h = hashlib.sha256(str(token).encode()).hexdigest()
        with self.lock:
            for email, rec in self._load().items():
                exp = (rec.get("sessions") or {}).get(h)
                if exp and time.time() < exp:
                    return email
        return ""

    def logout(self, token):
        h = hashlib.sha256(str(token or "").encode()).hexdigest()
        with self.lock:
            d = self._load()
            for rec in d.values():
                (rec.get("sessions") or {}).pop(h, None)
            self._save(d)
        return True

    def link_telegram(self, token, telegram_id):
        """Link a Telegram account to the logged-in account.

        After linking, every login and password change needs the OTP
        sent to that Telegram account."""
        email = self.session_email(token)
        try:
            telegram_id = int(telegram_id)
        except Exception:
            return False
        if not email or telegram_id <= 0:
            return False
        with self.lock:
            d = self._load()
            for other, rec in d.items():
                if other != email and rec.get("telegram_id") == telegram_id:
                    return False
            d[email]["telegram_id"] = telegram_id
            self._save(d)
            return True


STORE = AuthStore()


def send_telegram_otp(telegram_id, code):
    """Deliver OTP via Bot API. Token comes from the environment only."""
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "")
    if not token:
        return False
    payload = json.dumps({
        "chat_id": telegram_id,
        "text": f"🔑 তোমার Mahadi Ai OTP: {code}\n⏳ ১০ মিনিট চলবে, কাউকে দেবে না।",
    }).encode()
    req = urllib.request.Request(
        f"https://api.telegram.org/bot{token}/sendMessage",
        data=payload, headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            return resp.status == 200
    except Exception:
        return False


class Handler(BaseHTTPRequestHandler):
    server_version = "MahadiAi/1.0"

    def log_message(self, *args):
        pass  # never log request bodies / credentials

    # -- response helpers ---------------------------------------------
    def _headers(self, code, ctype, length):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(length))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        origin = self.headers.get("Origin", "")
        if origin and origin == CORS_ORIGIN:
            self.send_header("Access-Control-Allow-Origin", origin)
            self.send_header("Vary", "Origin")
        self.end_headers()

    def send_bytes(self, data, ctype, code=200):
        self._headers(code, ctype, len(data))
        if self.command != "HEAD":
            self.wfile.write(data)

    def send_json(self, obj, code=200):
        self.send_bytes(json.dumps(obj, ensure_ascii=False).encode(),
                        "application/json; charset=utf-8", code)

    # -- routes ---------------------------------------------------------
    def do_OPTIONS(self):
        origin = self.headers.get("Origin", "")
        self.send_response(204)
        if origin and origin == CORS_ORIGIN:
            self.send_header("Access-Control-Allow-Origin", origin)
            self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
            self.send_header("Access-Control-Allow-Headers", "Content-Type")
            self.send_header("Vary", "Origin")
        self.send_header("Content-Length", "0")
        self.end_headers()

    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        path = self.path.split("?", 1)[0]
        if path == "/api/health":
            self.send_json({
                "ok": True, "app": "Mahadi Ai Mini App",
                "auth": True,
                "otp_delivery": bool(os.environ.get("TELEGRAM_BOT_TOKEN")),
            })
        elif path in STATIC_FILES:
            name, ctype = STATIC_FILES[path]
            try:
                with open(os.path.join(BASE, name), "rb") as f:
                    self.send_bytes(f.read(), ctype)
            except OSError:
                self.send_json({"error": "not found"}, 404)
        else:
            # Whitelist only: server.py, accounts.json etc. never served.
            self.send_json({"error": "not found"}, 404)

    def do_POST(self):
        path = self.path.split("?", 1)[0]
        try:
            length = int(self.headers.get("Content-Length", 0))
        except ValueError:
            length = 0
        if length < 0 or length > MAX_BODY:
            self.send_json({"ok": False, "error": "request too large"}, 413)
            return
        try:
            body = json.loads(self.rfile.read(length) or b"{}")
            if not isinstance(body, dict):
                raise ValueError("bad body")
        except Exception:
            self.send_json({"ok": False, "error": "bad request"}, 400)
            return

        email = str(body.get("email", ""))[:200]
        password = str(body.get("password", ""))[:200]
        otp = str(body.get("otp", ""))[:12]
        token = str(body.get("token", ""))[:200]

        if path == "/api/auth/otp":
            code, telegram_id = STORE.request_otp(email)
            if code and telegram_id:
                send_telegram_otp(telegram_id, code)
            # Generic response either way (no account enumeration).
            self.send_json({"ok": True, "message":
                            "ইমেইলটা যুক্ত থাকলে OTP তোমার Telegram-এ গেছে।"})
        elif path == "/api/auth/set-password":
            ok, new_token = STORE.set_password(email, otp, password)
            if ok:
                self.send_json({"ok": True, "token": new_token,
                                "email": norm_email(email)})
            else:
                self.send_json({"ok": False, "error":
                                "OTP ঠিক নয়/মেয়াদ শেষ, অথবা পাসওয়ার্ড ৮ অক্ষরের কম।"}, 400)
        elif path == "/api/auth/login":
            ok, new_token = STORE.login(email, password, otp)
            if ok:
                self.send_json({"ok": True, "token": new_token,
                                "email": norm_email(email)})
            else:
                self.send_json({"ok": False,
                                "error": "ইমেইল/পাসওয়ার্ড/OTP মেলেনি।"}, 401)
        elif path == "/api/auth/me":
            found = STORE.session_email(token)
            self.send_json({"ok": bool(found), "email": found})
        elif path == "/api/auth/logout":
            STORE.logout(token)
            self.send_json({"ok": True})
        elif path == "/api/auth/link-telegram":
            ok = STORE.link_telegram(token, body.get("telegram_id"))
            self.send_json({"ok": ok}, 200 if ok else 400)
        else:
            self.send_json({"error": "not found"}, 404)


def main():
    port = int(os.environ.get("PORT", "10000"))
    print(f"Mahadi Ai backend on 0.0.0.0:{port}", flush=True)
    ThreadingHTTPServer(("0.0.0.0", port), Handler).serve_forever()


if __name__ == "__main__":
    main()
