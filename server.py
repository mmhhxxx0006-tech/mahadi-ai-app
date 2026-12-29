#!/usr/bin/env python3
"""Mahadi Ai Mini App backend for Render (stdlib only, no secrets in code).

Serves the static Mini App (index.html, profile-photo.jpg) and the
Email + Password + OTP auth API the login panel already calls:

    GET  /api/health
    POST /api/auth/otp           {email}
    POST /api/auth/signup        {email, password, refer_code, otp}
    POST /api/auth/set-password  {email, password, otp, refer_code}
    POST /api/auth/login         {email, password, otp}
    POST /api/auth/me            {token}
    POST /api/auth/logout        {token}
    POST /api/auth/link-telegram {token, telegram_id}
    POST /api/image              {prompt, image_base64?, mime?}
        Nano Banana (gemini-2.5-flash-image) INSIDE the app; key from
        GEMINI_API_KEY env only, never sent to the browser. 7/day/IP.
    POST /api/voice              {text, model} ElevenLabs first, free fallback. 20/day/IP.
    POST /api/video              {mode: flow|vids, prompt, duration,
        ratio, scenes, voice, music, text, image_base64?} -> job+ETA
    GET  /api/video/<id>         status + ETA/remaining + engine
    GET  /api/video/<id>/file    finished MP4 (player + download)
        Flow/Vids INSIDE the app reusing bot.py Omni + fallbacks.
        Flow 5/day/IP, Vids 20/day/IP. Jobs in /tmp (lost on restart).

Safety design (same rules as bot.py):
- Passwords are never stored in plain text: PBKDF2-HMAC-SHA256 + salt.
- OTPs are 6 digits, stored hashed, 10-minute expiry, max 5 tries.
- Session tokens are random, stored hashed, 7-day expiry.
- Generic error messages (no account enumeration); passwords, OTPs and
  tokens are never logged or returned (except a fresh session token).
- OTP delivery: to the account email (Gmail etc.) ONLY if SMTP is
  configured in the host environment (SMTP_HOST/SMTP_PORT/SMTP_USER/
  SMTP_PASS/SMTP_FROM; for Gmail use an App Password, never the real
  Gmail password), and/or to the linked Telegram account if
  TELEGRAM_BOT_TOKEN is set. Secrets must never be committed to git.
  With neither configured, OTP cannot be delivered and the API/UI
  say so honestly instead of pretending an email was sent.
- Signup accepts an optional refer code (another account's MAI-XXXXXX
  code, or ref_<telegram_id>); each account gets its own refer code
  and a referral count. A valid refer code at signup gives the NEW
  user 1,000 free fun tokens, once only (account "tokens" balance).
  Fun tokens/points inside the bot/app only - never money or crypto,
  cannot be withdrawn.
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

Telegram webhook (Mahadi chose Render free webhook 29 Dec 2026):
    POST /telegram/webhook   Telegram update JSON
Same free service also runs the bot (bot.py imported from repo root):
follow gate only, Gemini-only brain, Nano Banana images, credits.
Auth: X-Telegram-Bot-Api-Secret-Token must equal WEBHOOK_SECRET env
(setWebhook secret_token); endpoint refuses (503) until both
WEBHOOK_SECRET and TELEGRAM_BOT_TOKEN are set in the dashboard.
Updates are handled in a thread; 200 is returned immediately.
Free instance sleeps when idle: first message can take ~1 minute.
Bot state lives in DATA_DIR (/tmp on Render = ephemeral, resets).
"""
import base64
import hashlib
import hmac
import json
import os
import re
import secrets
import smtplib
import sys
import ssl
import threading
import time
import urllib.error
import urllib.request
from email.message import EmailMessage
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
REFER_BONUS_TOKENS = 1000  # fun tokens only, not money/crypto
VERSION = "webhook-v1"  # deploy marker shown by /api/health
WEBHOOK_PATH = "/telegram/webhook"
WEBHOOK_MAX_BODY = 1024 * 1024
_seen_updates = set()
_seen_lock = threading.Lock()
_bot = None
_bot_import_error = ""
try:
    if BASE not in sys.path:
        sys.path.insert(0, BASE)
    import bot as _bot_module
    _bot = _bot_module
except Exception as _e:  # auth/static must keep working even if bot breaks
    _bot_import_error = f"{type(_e).__name__}: {_e}"[:200]

def _run_update(upd):
    try:
        _bot.handle_update(upd)
    except Exception:
        pass  # bot logs internally; never fail the webhook response


def norm_email(email):
    email = (email or "").strip().lower()
    return email if EMAIL_RE.fullmatch(email) else ""


REFER_RE = re.compile(r"(?:MAI-[A-Z0-9]{6}|REF_\d{3,20}|\d{3,20})")


def norm_refer_code(code):
    code = re.sub(r"\s+", "", str(code or "")).upper()
    code = code.replace("REF-", "REF_")
    return code if REFER_RE.fullmatch(code) else ""


def smtp_configured():
    return bool(os.environ.get("SMTP_HOST") and os.environ.get("SMTP_USER")
                and os.environ.get("SMTP_PASS"))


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

    # -- refer codes --------------------------------------------------
    @staticmethod
    def _ensure_refer(rec, d):
        if not rec.get("refer_code"):
            alphabet = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"
            while True:
                code = "MAI-" + "".join(
                    secrets.choice(alphabet) for _ in range(6))
                if all(r.get("refer_code") != code for r in d.values()):
                    break
            rec["refer_code"] = code
        rec.setdefault("referral_count", 0)
        rec.setdefault("referred_by", "")
        rec.setdefault("tokens", 0)
        rec.setdefault("refer_bonus_claimed", False)
        return rec["refer_code"]

    @staticmethod
    def _claim_refer_bonus(rec):
        """1000 fun tokens once when a valid refer code was applied."""
        if not rec.get("referred_by") or rec.get("refer_bonus_claimed"):
            return 0
        rec["refer_bonus_claimed"] = True
        rec["tokens"] = int(rec.get("tokens", 0) or 0) + REFER_BONUS_TOKENS
        rec["refer_bonus_notice"] = REFER_BONUS_TOKENS
        return REFER_BONUS_TOKENS

    def _apply_refer(self, d, email, rec, refer_code):
        """Apply optional refer code once, at signup. Returns
        (ok, applied): ok=False only when a code was given but does
        not belong to any account (so the form can say so honestly)."""
        code = norm_refer_code(refer_code)
        if not str(refer_code or "").strip():
            return True, False
        if not code:
            return False, False
        for other_email, other in d.items():
            if other_email == email:
                continue
            self._ensure_refer(other, d)
            match = (other.get("refer_code") == code or
                     (other.get("telegram_id") and
                      code in (str(other["telegram_id"]),
                               "REF_" + str(other["telegram_id"]))))
            if match:
                newly = not rec.get("referred_by")
                if newly:
                    rec["referred_by"] = other["refer_code"]
                    other["referral_count"] = int(
                        other.get("referral_count", 0) or 0) + 1
                    self._claim_refer_bonus(rec)
                return True, newly
        # A bare ref_<telegram_id> from the bot counts even before that
        # person made a web account; count is kept on a stub record.
        m = re.fullmatch(r"(?:REF_)?(\d{3,20})", code)
        if m:
            stub_key = "telegram:" + m.group(1)
            stub = d.setdefault(stub_key, {
                "email": "", "telegram_id": int(m.group(1)),
                "pw_salt": "", "pw_hash": "", "sessions": {}})
            self._ensure_refer(stub, d)
            newly = not rec.get("referred_by")
            if newly:
                rec["referred_by"] = "REF_" + m.group(1)
                stub["referral_count"] = int(
                    stub.get("referral_count", 0) or 0) + 1
                self._claim_refer_bonus(rec)
            return True, newly
        return False, False

    def account_info(self, email):
        email = norm_email(email)
        with self.lock:
            d = self._load()
            rec = d.get(email) if email else None
            if not rec:
                return {}
            code = self._ensure_refer(rec, d)
            self._claim_refer_bonus(rec)
            awarded = int(rec.pop("refer_bonus_notice", 0) or 0)
            self._save(d)
            return {"email": email, "refer_code": code,
                    "referral_count": int(rec.get("referral_count", 0) or 0),
                    "referred_by": rec.get("referred_by", ""),
                    "tokens": int(rec.get("tokens", 0) or 0),
                    "refer_bonus_tokens": REFER_BONUS_TOKENS,
                    "refer_bonus_claimed": bool(
                        rec.get("refer_bonus_claimed")),
                    "refer_bonus_awarded": awarded}

    # -- API ----------------------------------------------------------
    def request_otp_delivery(self, email):
        """Returns dict(code, telegram_id, email) or empty dict.
        Caller delivers ONLY to that email / Telegram account and
        answers the web user generically about account existence."""
        email = norm_email(email)
        if not email:
            return {}
        with self.lock:
            if self._rate_limited(self._otp_sent, email, 5, 3600):
                return {}
            d = self._load()
            rec = d.get(email)
            if rec is None:
                # Signup step 1: Gmail code BEFORE the account exists,
                # so a placeholder record holds the hashed OTP. No
                # password/session yet; signup completes it.
                rec = {"email": email, "telegram_id": None,
                       "pw_salt": "", "pw_hash": "",
                       "created": time.strftime("%Y-%m-%d"),
                       "sessions": {}}
                d[email] = rec
            code = self._new_otp(rec)
            self._save(d)
            self._otp_sent.setdefault(email, []).append(time.time())
            return {"code": code, "email": email,
                    "telegram_id": int(rec["telegram_id"])
                    if rec.get("telegram_id") else None}

    def request_otp(self, email):
        """Backward-compatible (code, telegram_id) wrapper."""
        got = self.request_otp_delivery(email)
        if not got:
            return None, None
        return got["code"], got["telegram_id"]

    def set_password(self, email, otp_code, password, refer_code=""):
        """New email -> register (optional refer code). Existing
        account -> OTP required. Returns (ok, token_or_error_key)."""
        email = norm_email(email)
        if not email or len(password or "") < 8:
            return False, "weak_password"
        with self.lock:
            d = self._load()
            rec = d.get(email)
            is_new = rec is None or not rec.get("pw_hash")
            if rec is None:
                rec = {"email": email, "telegram_id": None,
                       "pw_salt": "", "pw_hash": "",
                       "created": time.strftime("%Y-%m-%d"), "sessions": {}}
                d[email] = rec
            if rec.get("pw_hash") and not self._check_otp(rec, otp_code):
                self._save(d)  # persist OTP try count
                return False, "bad_otp"
            elif is_new and (smtp_configured() or otp_code) \
                    and not self._check_otp(rec, otp_code):
                # Gmail OTP configured -> signup MUST prove the code
                # sent to that Gmail. Without SMTP, OTP stays optional
                # so nobody is locked out (form says so honestly).
                self._save(d)
                return False, "bad_otp"
            self._ensure_refer(rec, d)
            if is_new and str(refer_code or "").strip():
                ok, _applied = self._apply_refer(d, email, rec, refer_code)
                if not ok:
                    return False, "bad_refer"
            self._claim_refer_bonus(rec)
            salt = secrets.token_hex(16)
            rec["pw_salt"] = salt
            rec["pw_hash"] = hash_secret(password, salt)
            rec["sessions"] = {}
            token = self._new_session(rec)
            self._save(d)
            return True, token

    def signup(self, email, password, refer_code="", otp_code=""):
        """Explicit signup form: fails if the account already has a
        password (use login instead). Returns (ok, token_or_key)."""
        email = norm_email(email)
        if not email or len(password or "") < 8:
            return False, "weak_password"
        with self.lock:
            rec = self._load().get(email)
            if rec and rec.get("pw_hash"):
                return False, "exists"
        return self.set_password(email, otp_code, password, refer_code)

    def login(self, email, password, otp_code=""):
        """Gmail+password login. When Gmail OTP delivery (SMTP) is
        configured, the code sent to that Gmail is REQUIRED; without
        SMTP it is checked only when provided, so nobody is locked
        out while email delivery is not set up."""
        email = norm_email(email)
        with self.lock:
            if email and self._rate_limited(self._login_fails, email, 10, 900):
                return False, None
            d = self._load()
            rec = d.get(email) if email else None
            ok = bool(rec and rec.get("pw_hash")) and hmac.compare_digest(
                hash_secret(password or "", rec["pw_salt"]), rec["pw_hash"])
            if ok and (smtp_configured() or otp_code):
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


    def telegram_status(self, telegram_id):
        """Bot entry check: has this Telegram account completed the
        Gmail+password signup/login form? Returns email or ''."""
        try:
            telegram_id = int(telegram_id)
        except Exception:
            return ""
        if telegram_id <= 0:
            return ""
        with self.lock:
            for email, rec in self._load().items():
                if rec.get("telegram_id") == telegram_id and rec.get("pw_hash"):
                    return email
        return ""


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


def send_email_otp(email, code):
    """Deliver OTP to the account email via SMTP, if configured.

    Env: SMTP_HOST, SMTP_PORT (587), SMTP_USER, SMTP_PASS (Gmail:
    App Password), SMTP_FROM (defaults to SMTP_USER), SMTP_SSL=1 for
    implicit TLS (port 465) instead of STARTTLS. No env -> False and
    the caller must say honestly that Gmail OTP is not set up."""
    if not smtp_configured() or not norm_email(email):
        return False
    host = os.environ["SMTP_HOST"]
    port = int(os.environ.get("SMTP_PORT", "587") or 587)
    user = os.environ["SMTP_USER"]
    sender = os.environ.get("SMTP_FROM") or user
    msg = EmailMessage()
    msg["Subject"] = "Mahadi Ai OTP কোড"
    msg["From"] = sender
    msg["To"] = email
    msg.set_content(
        f"আসসালামু আলাইকুম!\n\nতোমার Mahadi Ai OTP: {code}\n"
        "⏳ কোডটা ১০ মিনিট চলবে, কাউকে দেবে না।\n"
        "তুমি OTP না চাইলে এই মেইল উপেক্ষা করো।")
    try:
        if os.environ.get("SMTP_SSL") == "1" or port == 465:
            with smtplib.SMTP_SSL(host, port, timeout=15,
                                  context=ssl.create_default_context()) as smtp:
                smtp.login(user, os.environ["SMTP_PASS"])
                smtp.send_message(msg)
        else:
            with smtplib.SMTP(host, port, timeout=15) as smtp:
                smtp.starttls(context=ssl.create_default_context())
                smtp.login(user, os.environ["SMTP_PASS"])
                smtp.send_message(msg)
        return True
    except Exception:
        return False


# ---------- Nano Banana image inside the app (29 Dec 2026) ----------
# Mahadi: image prompt option must be inside the app, not only bot.
# Key stays server-side (GEMINI_API_KEY env); browser never sees it.
IMAGE_MODEL = "gemini-2.5-flash-image"
IMAGE_MAX_BODY = 8 * 1024 * 1024
IMAGE_PROMPT_MAX = 2000
IMAGE_B64_MAX = 6 * 1024 * 1024
IMAGE_DAILY_LIMIT = 7
_image_usage = {}  # (dhaka_date, ip) -> attempts reaching Gemini
_image_lock = threading.Lock()
FACE_PRESERVE_PROMPT = (
    "IMPORTANT face rule: if any person or face appears, keep the face "
    "completely unchanged and true to the description/reference — same "
    "identity, same facial features, eyes, nose, lips, jawline, skin tone, "
    "age and expression; do not change, swap, reshape or beautify the face "
    "into a different person; natural symmetrical face, correct eyes and "
    "hands, accurate anatomy, no distorted face, no extra fingers")

class ImageQuotaError(Exception):
    pass

class ImageGenError(Exception):
    pass

def _dhaka_date(now=None):
    return time.strftime("%Y-%m-%d", time.gmtime((now or time.time()) + 6 * 3600))

def _image_remaining(ip, now=None):
    with _image_lock:
        used = _image_usage.get((_dhaka_date(now), ip), 0)
    return max(0, IMAGE_DAILY_LIMIT - used)

def _image_reserve(ip, now=None):
    """Count one attempt; returns remaining after, or -1 if over limit."""
    key = (_dhaka_date(now), ip)
    with _image_lock:
        used = _image_usage.get(key, 0)
        if used >= IMAGE_DAILY_LIMIT:
            return -1
        _image_usage[key] = used + 1
        # prune old days
        for k in [k for k in _image_usage if k[0] != key[0]]:
            del _image_usage[k]
        return IMAGE_DAILY_LIMIT - used - 1

def _gemini_image(prompt, image_b64="", mime="image/jpeg"):
    """Call Nano Banana; returns (image_base64, mime). Mocked in tests.
    Raises ImageQuotaError on 429, ImageGenError otherwise/no key."""
    key = os.environ.get("GEMINI_API_KEY", "")
    if not key:
        raise ImageGenError("no_key")
    parts = []
    if image_b64:
        parts.append({"inlineData": {"mimeType": mime, "data": image_b64}})
    parts.append({"text": prompt + "\n" + FACE_PRESERVE_PROMPT})
    body = {"contents": [{"role": "user", "parts": parts}],
            "generationConfig": {"responseModalities": ["TEXT", "IMAGE"]}}
    req = urllib.request.Request(
        f"https://generativelanguage.googleapis.com/v1beta/models/"
        f"{IMAGE_MODEL}:generateContent",
        data=json.dumps(body, ensure_ascii=False).encode("utf-8"),
        headers={"Content-Type": "application/json; charset=utf-8",
                 "x-goog-api-key": key})
    try:
        with urllib.request.urlopen(req, timeout=120) as r:
            d = json.loads(r.read())
    except urllib.error.HTTPError as e:
        if e.code == 429:
            raise ImageQuotaError("quota") from None
        raise ImageGenError(f"http_{e.code}") from None
    except Exception as e:
        raise ImageGenError(type(e).__name__) from None
    try:
        cand_parts = d["candidates"][0]["content"]["parts"]
    except Exception:
        cand_parts = []
    for part in cand_parts:
        inline = part.get("inlineData") or part.get("inline_data") or {}
        m = inline.get("mimeType") or inline.get("mime_type") or ""
        if inline.get("data") and m.startswith("image/"):
            return inline["data"], m
    raise ImageGenError("no_image")


# ---------- Flow + Vids video INSIDE the app (29 Dec 2026) ----------
# Mahadi: video must be created inside the app (both Flow and Vids),
# with how many seconds it will take shown. Async jobs: POST returns
# job_id + eta_seconds at once; app polls status (remaining estimate)
# and plays/downloads the MP4 here. Rendering reuses bot.py: Gemini
# Omni 1.2 Flash first (paid tier; may 429/no balance), honest
# fallback labelled as such (Flow: Nano Banana + camera movement;
# Vids: scene cards + voiceover). Keys stay server-side env only.
VIDEO_MAX_BODY = 8 * 1024 * 1024
VIDEO_PROMPT_MAX = 2000
VIDEO_LIMITS = {"flow": 5, "vids": 20, "grok": 5}  # per IP per Dhaka day
VIDEO_JOB_DIR = os.environ.get("VIDEO_JOB_DIR", "/tmp/mahadi-video-jobs")
VIDEO_JOB_TTL = 2 * 3600
_video_usage = {}   # (date, ip, mode) -> jobs started
_video_jobs = {}    # id -> job dict
_video_lock = threading.Lock()

def _video_eta(mode, duration=10, scenes=6):
    """Rough render estimate shown BEFORE start and counted down."""
    if mode == "grok":
        return int(90 + duration * 12)        # xAI async generation
    if mode == "vids":
        return int(40 + scenes * 14)          # Omni try + scene render
    return int(50 + duration * 6)             # Omni try + fallback

def _video_remaining(ip, mode, now=None):
    with _video_lock:
        used = _video_usage.get((_dhaka_date(now), ip, mode), 0)
    return max(0, VIDEO_LIMITS[mode] - used)

def _video_reserve(ip, mode, now=None):
    key = (_dhaka_date(now), ip, mode)
    with _video_lock:
        used = _video_usage.get(key, 0)
        if used >= VIDEO_LIMITS[mode]:
            return -1
        _video_usage[key] = used + 1
        for k in [k for k in _video_usage if k[0] != key[0]]:
            del _video_usage[k]
        return VIDEO_LIMITS[mode] - used - 1

def _video_cleanup(now=None):
    now = now or time.time()
    with _video_lock:
        old = [j for j, job in _video_jobs.items()
               if now - job.get("created", now) > VIDEO_JOB_TTL]
        for j in old:
            job = _video_jobs.pop(j, {})
            try:
                if job.get("file"):
                    os.remove(job["file"])
            except OSError:
                pass
        # hard cap: keep newest 20 jobs
        while len(_video_jobs) > 20:
            j = min(_video_jobs, key=lambda x: _video_jobs[x]["created"])
            job = _video_jobs.pop(j, {})
            try:
                if job.get("file"):
                    os.remove(job["file"])
            except OSError:
                pass

def _omni_video(prompt, duration, ratio, image_bytes=None):
    """Gemini Omni via bot module; bytes or None. Mocked in tests
    through _render_video_job, never called for real there."""
    if not _bot or not _bot._gemini_ready("video"):
        return None
    images = []
    if image_bytes:
        mime = ("image/png" if image_bytes[:8] == b"\x89PNG\r\n\x1a\n"
                else "image/jpeg")
        images = [(image_bytes, mime)]
    try:
        data, _mime, _iid = _bot._gemini().video(
            prompt, images=images, video_data=None,
            task="image_to_video" if images else "text_to_video",
            duration=duration, aspect_ratio=ratio, resolution="720p",
            previous_interaction_id=None)
    except Exception as e:
        try:
            _bot._gemini_failed("video", e)
        except Exception:
            pass
        return None
    return data if data and len(data) > 10000 else None

def _render_flow(job):
    prompt, duration, ratio = job["prompt"], job["duration"], job["ratio"]
    image = job.get("image_bytes")
    full = prompt or "Animate this scene cinematically with natural motion and sound."
    if image:
        full += (". Keep every person/character/object exactly the same as in "
                 "the reference image: same face, identity, clothes and "
                 "colours; do not change or swap any face.")
    vid = _omni_video(full, duration, ratio, image)
    if vid:
        return vid, "Gemini Omni 1.2 Flash (আসল মোশন, শব্দসহ)"
    img = image or _bot.image_from_text(prompt, "galada", "nanobanana")
    local_card = False
    if not img:
        # Omni paid + Nano quota exhausted: deliver local scene card
        # video honestly labelled instead of an error.
        img = _bot._local_poster(prompt or "Mahadi Ai Flow Video", "galada")
        local_card = True
    cap = prompt if prompt and re.search(r"[\u0980-\u09FF]", prompt) else None
    vid = _bot.ken_burns(img, seconds=min(10, duration), caption=cap)
    return vid, ("বিকল্প: লোকাল সিন কার্ড + ক্যামেরা মুভমেন্ট (Omni paid লিমিট + Nano Banana কোটা শেষ, চরিত্র নড়ে না)"
                 if local_card else
                 "বিকল্প: Nano Banana ছবি + ক্যামেরা মুভমেন্ট (Omni লিমিট/ব্যালেন্সে ছিল, চরিত্র নড়ে না)")

def _render_vids(job):
    prompt, scenes_n, ratio = job["prompt"], job["scenes"], job["ratio"]
    opts = {"voice": job["voice"], "music": job["music"], "text": job["text"]}
    full = (prompt + ". Cinematic video, natural character motion, rich "
            "modern look, "
            + ("clear Bangla dialogue/voiceover, " if opts["voice"] else "no dialogue, ")
            + ("soft background music, " if opts["music"] else "no background music, ")
            + "no text overlay, no watermark.")
    vid = _omni_video(full, 10, ratio)
    if vid:
        return vid, "Gemini Omni 1.2 Flash (Veo-স্টাইল আসল মোশন)"
    scenes = _bot._vids_scenes(prompt, scenes_n)
    vid, _v, _m = _bot._vids_render(0, prompt, scenes, opts)
    return vid, "বিকল্প: Vids-স্টাইল সিন কার্ড + ভয়েসওভার (Omni লিমিট/ব্যালেন্সে ছিল, ক্যামেরা মুভমেন্ট)"

def _render_grok(job):
    if not os.environ.get("XAI_API_KEY"):
        raise RuntimeError("grok_no_key")
    prompt = job["prompt"] or "Cinematic video with natural motion and sound."
    if job.get("image_bytes"):
        prompt += (". Keep every person/character exactly the same as in "
                   "the image: same face, identity, clothes and colours.")
    try:
        vid = _bot._EnvXAI().video(prompt, image_bytes=job.get("image_bytes"),
                                   duration=min(15, job["duration"]),
                                   aspect_ratio=job["ratio"], resolution="720p")
    except Exception as e:
        status = getattr(e, "status", None)
        raise RuntimeError("grok_balance" if status in (401, 402, 403)
                           else "grok_failed") from None
    if not vid or len(vid) < 10000:
        raise RuntimeError("grok_failed")
    return vid, "Grok Imagine Video (xAI, আসল মোশন)"

def _render_video_job(job):
    """(mp4_bytes, engine_label). Mocked in tests."""
    if not _bot:
        raise RuntimeError("bot_unavailable")
    if job["mode"] == "grok":
        return _render_grok(job)
    return _render_flow(job) if job["mode"] == "flow" else _render_vids(job)

def _run_video_job(job_id):
    with _video_lock:
        job = _video_jobs.get(job_id)
        if not job:
            return
        job["status"] = "rendering"
        job["started"] = time.time()
    try:
        vid, engine = _render_video_job(job)
        if not vid or len(vid) < 10000:
            raise RuntimeError("empty")
        os.makedirs(VIDEO_JOB_DIR, exist_ok=True)
        path = os.path.join(VIDEO_JOB_DIR, job_id + ".mp4")
        with open(path, "wb") as f:
            f.write(vid)
        with _video_lock:
            job.update(status="done", engine=engine, file=path,
                       size=len(vid), finished=time.time())
    except Exception as e:
        msg = {
            "quota": "⚠️ Gemini-র লিমিট শেষ থাকায় ভিডিও হলো না — কাল কোটা রিসেট হলে আবার চেষ্টা করো।",
            "grok_no_key": "🚀 Grok ভিডিও এখনো চালু হয়নি — Render-এ XAI_API_KEY বসানো নেই (xAI paid API key লাগবে)। Flow/Vids ব্যবহার করো।",
            "grok_balance": "⚠️ Grok ভিডিও হলো না — xAI ব্যালেন্স/বিলিং শেষ বা key-তে অনুমতি নেই।",
            "grok_failed": "⚠️ Grok ভিডিও হলো না — Grok API লিমিট/সময় শেষ, পরে আবার চেষ্টা করো।",
        }.get(str(e), "⚠️ ভিডিও বানানো গেল না — একটু পরে আবার চেষ্টা করো, অথবা বটে বানাও।")
        with _video_lock:
            job.update(status="error", error=msg, finished=time.time())

def _video_public(job, now=None):
    now = now or time.time()
    eta = job["eta_seconds"]
    if job["status"] == "done":
        remaining, progress = 0, 100
    elif job["status"] == "error":
        remaining, progress = 0, 100
    else:
        elapsed = now - job.get("started", job["created"])
        remaining = max(5, int(round(eta - elapsed)))
        progress = max(2, min(95, int(elapsed / max(1, eta) * 100)))
    return {"ok": True, "job_id": job["id"], "mode": job["mode"],
            "status": job["status"], "eta_seconds": eta,
            "remaining_seconds": remaining, "progress": progress,
            "engine": job.get("engine", ""), "error": job.get("error", ""),
            "remaining_today": job.get("remaining_today")}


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
                "auth": True, "signup": True,
                "refer_bonus_tokens": REFER_BONUS_TOKENS,
                "otp_delivery_email": smtp_configured(),
                "otp_delivery_telegram": bool(
                    os.environ.get("TELEGRAM_BOT_TOKEN")),
                "otp_delivery": smtp_configured() or bool(
                    os.environ.get("TELEGRAM_BOT_TOKEN")),
                "version": VERSION,
                "bot_webhook": bool(_bot and os.environ.get("WEBHOOK_SECRET")
                                    and os.environ.get("TELEGRAM_BOT_TOKEN")),
                "bot_import_ok": bool(_bot),
                "image_in_app": bool(os.environ.get("GEMINI_API_KEY")),
                "video_in_app": bool(_bot),
                "grok_video": bool(os.environ.get("XAI_API_KEY")),
                "elevenlabs_env": bool(os.environ.get("ELEVENLABS_API_KEY")),
                "voice_in_app": bool(_bot),
            })
        elif path.startswith("/api/video/"):
            self._api_video_get(path)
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

    def _telegram_webhook(self, length):
        secret = os.environ.get("WEBHOOK_SECRET", "")
        if not secret or not os.environ.get("TELEGRAM_BOT_TOKEN") or not _bot:
            self.send_json({"ok": False, "error": "webhook not configured"}, 503)
            return
        given = self.headers.get("X-Telegram-Bot-Api-Secret-Token", "")
        if not hmac.compare_digest(given, secret):
            self.send_json({"ok": False, "error": "forbidden"}, 403)
            return
        if length < 0 or length > WEBHOOK_MAX_BODY:
            self.send_json({"ok": False, "error": "request too large"}, 413)
            return
        try:
            upd = json.loads(self.rfile.read(length) or b"{}")
            if not isinstance(upd, dict):
                raise ValueError("bad update")
        except Exception:
            self.send_json({"ok": False, "error": "bad request"}, 400)
            return
        uid = upd.get("update_id")
        with _seen_lock:
            duplicate = uid in _seen_updates
            if uid is not None:
                _seen_updates.add(uid)
                if len(_seen_updates) > 5000:
                    _seen_updates.clear(); _seen_updates.add(uid)
        if not duplicate:
            threading.Thread(target=_run_update, args=(upd,),
                             daemon=True).start()
        self.send_json({"ok": True})


    def _client_ip(self):
        xff = self.headers.get("X-Forwarded-For", "")
        if xff:
            return xff.split(",")[0].strip()[:64]
        return (self.client_address[0] if self.client_address else "?")[:64]

    def _api_image(self, length):
        if length < 0 or length > IMAGE_MAX_BODY:
            self.send_json({"ok": False, "error": "ছবিটা অনেক বড় — ছোট ছবি দাও।"}, 413)
            return
        try:
            body = json.loads(self.rfile.read(length) or b"{}")
            if not isinstance(body, dict):
                raise ValueError("bad body")
        except Exception:
            self.send_json({"ok": False, "error": "bad request"}, 400)
            return
        prompt = str(body.get("prompt", "")).strip()
        if not prompt:
            self.send_json({"ok": False, "error": "ছবির বর্ণনা (prompt) লেখো।"}, 400)
            return
        if len(prompt) > IMAGE_PROMPT_MAX:
            self.send_json({"ok": False, "error": "বর্ণনা অনেক লম্বা — ছোট করে লেখো।"}, 400)
            return
        image_b64 = str(body.get("image_base64", "") or "")
        mime = str(body.get("mime", "image/jpeg") or "image/jpeg")
        if image_b64:
            if len(image_b64) > IMAGE_B64_MAX or mime not in (
                    "image/jpeg", "image/png", "image/webp"):
                self.send_json({"ok": False, "error": "ছবিটা অনেক বড় বা ফরম্যাট ঠিক নয় (JPG/PNG/WEBP দাও)।"}, 400)
                return
            try:
                base64.b64decode(image_b64, validate=True)
            except Exception:
                self.send_json({"ok": False, "error": "ছবিটা পড়া গেল না — আবার দাও।"}, 400)
                return
        if not os.environ.get("GEMINI_API_KEY"):
            self.send_json({"ok": False, "error":
                            "⚠️ ছবি বানানোর সার্ভার এখন সেট করা নেই — বটে /image দিয়ে বানাও।"}, 503)
            return
        ip = self._client_ip()
        remaining = _image_reserve(ip)
        if remaining < 0:
            self.send_json({"ok": False, "remaining": 0, "error":
                            "আজকের ছবির লিমিট শেষ (দিনে ৭টা)। কাল আবার বানাতে পারবে।"}, 429)
            return
        try:
            out_b64, out_mime = _gemini_image(prompt, image_b64, mime)
        except ImageQuotaError:
            self.send_json({"ok": False, "remaining": remaining, "error":
                            "⚠️ Nano Banana-র ফ্রি লিমিট এখন শেষ — ছবি হলো না। অন্য মডেলে যাবো না, ফ্রি কোটা কাল রিসেট হলে আবার চেষ্টা করো।"}, 429)
            return
        except ImageGenError:
            self.send_json({"ok": False, "remaining": remaining, "error":
                            "⚠️ ছবি বানানো গেল না — একটু পরে আবার চেষ্টা করো, অথবা বটে /image দাও।"}, 502)
            return
        self.send_json({"ok": True, "image_base64": out_b64,
                        "mime": out_mime, "remaining": remaining})

    _voice_usage = {}
    def _api_voice(self, length):
        if length < 0 or length > MAX_BODY:
            self.send_json({"ok": False, "error": "request too large"}, 413); return
        try:
            body = json.loads(self.rfile.read(length) or b"{}")
            if not isinstance(body, dict): raise ValueError
        except Exception:
            self.send_json({"ok": False, "error": "bad request"}, 400); return
        text = str(body.get("text", "")).strip()[:600]
        model = str(body.get("model", "eleven_female"))
        if not text:
            self.send_json({"ok": False, "error": "যে লেখাটা ভয়েসে শুনতে চাও সেটা লেখো।"}, 400); return
        if not _bot:
            self.send_json({"ok": False, "error": "ভয়েস সার্ভার এখন তৈরি নয় — বটে /voice দাও।"}, 503); return
        if model not in _bot.VOICE_MODELS: model = "eleven_female"
        ip = self._client_ip(); key = (_dhaka_date(), ip)
        used = self._voice_usage.get(key, 0)
        if used >= 20:
            self.send_json({"ok": False, "remaining": 0, "error": "আজকের ভয়েসের লিমিট শেষ (দিনে ২০টা)। কাল আবার পারবে।"}, 429); return
        self._voice_usage[key] = used + 1
        try:
            data = _bot.tts(text, model)
        except Exception:
            self.send_json({"ok": False, "error": "⚠️ ভয়েস বানানো গেল না — একটু পরে আবার চেষ্টা করো।"}, 502); return
        engine = getattr(_bot, "last_tts_engine", "free-premium")
        self.send_json({"ok": True, "audio_base64": base64.b64encode(data).decode(),
                        "mime": "audio/mpeg", "engine": engine,
                        "engine_label": "💎 ElevenLabs আধুনিক ভয়েস" if engine == "elevenlabs" else "🌟 ফ্রি Premium ভয়েস (ElevenLabs কোটা/key নেই)",
                        "remaining": 20 - used - 1})

    def _api_video_get(self, path):
        parts = path.strip("/").split("/")
        job_id = parts[2] if len(parts) >= 3 else ""
        with _video_lock:
            job = _video_jobs.get(job_id)
            snapshot = dict(job) if job else None
        if not snapshot:
            self.send_json({"ok": False, "error":
                            "ভিডিওটা পাওয়া গেল না (সার্ভার restart হলে জব মুছে যায়) — আবার বানাও।"}, 404)
            return
        if len(parts) == 4 and parts[3] == "file":
            if snapshot["status"] != "done" or not snapshot.get("file"):
                self.send_json({"ok": False, "error": "ভিডিও এখনো তৈরি হয়নি।"}, 409)
                return
            try:
                with open(snapshot["file"], "rb") as f:
                    data = f.read()
            except OSError:
                self.send_json({"ok": False, "error": "ভিডিও ফাইলটা আর নেই — আবার বানাও।"}, 404)
                return
            self.send_response(200)
            self.send_header("Content-Type", "video/mp4")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Content-Disposition",
                             f'inline; filename="mahadi-ai-{snapshot["mode"]}-video.mp4"')
            self.send_header("X-Content-Type-Options", "nosniff")
            origin = self.headers.get("Origin", "")
            if origin and origin == CORS_ORIGIN:
                self.send_header("Access-Control-Allow-Origin", origin)
                self.send_header("Vary", "Origin")
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(data)
            return
        self.send_json(_video_public(snapshot))

    def _api_video(self, length):
        if length < 0 or length > VIDEO_MAX_BODY:
            self.send_json({"ok": False, "error": "ছবিটা অনেক বড় — ছোট ছবি দাও।"}, 413)
            return
        try:
            body = json.loads(self.rfile.read(length) or b"{}")
            if not isinstance(body, dict):
                raise ValueError("bad body")
        except Exception:
            self.send_json({"ok": False, "error": "bad request"}, 400)
            return
        mode = str(body.get("mode", "")).lower()
        prompt = str(body.get("prompt", "")).strip()
        if mode not in VIDEO_LIMITS:
            self.send_json({"ok": False, "error": "mode flow, vids বা grok দাও।"}, 400)
            return
        if not prompt:
            self.send_json({"ok": False, "error": "ভিডিওর বর্ণনা/বিষয় (prompt) লেখো।"}, 400)
            return
        if len(prompt) > VIDEO_PROMPT_MAX:
            self.send_json({"ok": False, "error": "বর্ণনা অনেক লম্বা — ছোট করে লেখো।"}, 400)
            return
        try:
            duration = int(body.get("duration", 10))
        except Exception:
            duration = 10
        duration = duration if duration in (5, 10, 15) else 10
        ratio = body.get("ratio") if body.get("ratio") in ("9:16", "16:9") else "9:16"
        try:
            scenes = max(3, min(8, int(body.get("scenes", 6))))
        except Exception:
            scenes = 6
        image_bytes = None
        image_b64 = str(body.get("image_base64", "") or "")
        if image_b64:
            if len(image_b64) > IMAGE_B64_MAX:
                self.send_json({"ok": False, "error": "ছবিটা অনেক বড় — ছোট ছবি দাও।"}, 400)
                return
            try:
                image_bytes = base64.b64decode(image_b64, validate=True)
            except Exception:
                self.send_json({"ok": False, "error": "ছবিটা পড়া গেল না — আবার দাও।"}, 400)
                return
        if not _bot:
            self.send_json({"ok": False, "error":
                            "⚠️ ভিডিও সার্ভার এখন তৈরি নয় — বটে বানাও।"}, 503)
            return
        ip = self._client_ip()
        remaining_today = _video_reserve(ip, mode)
        if remaining_today < 0:
            limit = VIDEO_LIMITS[mode]
            self.send_json({"ok": False, "remaining_today": 0, "error":
                            f"আজকের {mode} ভিডিওর লিমিট শেষ (দিনে {limit}টা)। কাল আবার বানাতে পারবে।"}, 429)
            return
        _video_cleanup()
        job_id = secrets.token_urlsafe(12)
        job = {"id": job_id, "mode": mode, "prompt": prompt,
               "duration": duration, "ratio": ratio, "scenes": scenes,
               "voice": bool(body.get("voice", True)),
               "music": bool(body.get("music", True)),
               "text": bool(body.get("text", True)),
               "image_bytes": image_bytes, "status": "queued",
               "created": time.time(),
               "eta_seconds": _video_eta(mode, duration, scenes),
               "remaining_today": remaining_today, "engine": "", "error": ""}
        with _video_lock:
            _video_jobs[job_id] = job
        threading.Thread(target=_run_video_job, args=(job_id,),
                         daemon=True).start()
        self.send_json(_video_public(job), 202)


    def do_POST(self):
        path = self.path.split("?", 1)[0]
        try:
            length = int(self.headers.get("Content-Length", 0))
        except ValueError:
            length = 0
        if path == WEBHOOK_PATH:
            self._telegram_webhook(length)
            return
        if path == "/api/image":
            self._api_image(length)
            return
        if path == "/api/video":
            self._api_video(length)
            return
        if path == "/api/voice":
            self._api_voice(length)
            return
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
        refer_code = str(body.get("refer_code", ""))[:40]

        if path == "/api/auth/otp":
            got = STORE.request_otp_delivery(email)
            emailed = bool(got) and send_email_otp(got["email"], got["code"])
            telegrammed = bool(got and got.get("telegram_id")) and \
                send_telegram_otp(got["telegram_id"], got["code"])
            # Honest about the channel, generic about account existence.
            if smtp_configured():
                message = ("অ্যাকাউন্ট থাকলে OTP তোমার Gmail/ইমেইলে "
                           "পাঠানো হয়েছে — Inbox/Spam দেখো।")
            elif os.environ.get("TELEGRAM_BOT_TOKEN"):
                message = ("⚠️ Gmail OTP এখন সেট করা নেই (SMTP নেই)। "
                           "অ্যাকাউন্ট Telegram-এর সাথে যুক্ত থাকলে "
                           "OTP Telegram-এ গেছে।")
            else:
                message = ("⚠️ Gmail OTP এখন সেট করা নেই (SMTP নেই), "
                           "Telegram OTP-ও সেট নেই — বটে /login দিয়ে "
                           "OTP নাও।")
            self.send_json({"ok": True, "message": message,
                            "otp_delivery_email": bool(emailed),
                            "otp_delivery_telegram": bool(
                                os.environ.get("TELEGRAM_BOT_TOKEN"))})
        elif path in ("/api/auth/signup", "/api/auth/set-password"):
            if path.endswith("signup"):
                ok, new_token = STORE.signup(email, password, refer_code, otp)
            else:
                ok, new_token = STORE.set_password(
                    email, otp, password, refer_code)
            if ok:
                info = STORE.account_info(email)
                self.send_json({"ok": True, "token": new_token,
                                "email": norm_email(email), **info})
            elif new_token == "exists":
                self.send_json({"ok": False, "error":
                                "এই ইমেইলে অ্যাকাউন্ট আছে — লগইন করো।"}, 409)
            elif new_token == "bad_refer":
                self.send_json({"ok": False, "error":
                                "রেফার কোডটা ঠিক নয় — খালি রেখেও "
                                "সাইন আপ করা যায়।"}, 400)
            else:
                self.send_json({"ok": False, "error":
                                "OTP ঠিক নয়/মেয়াদ শেষ, অথবা পাসওয়ার্ড ৮ অক্ষরের কম।"}, 400)
        elif path == "/api/auth/login":
            ok, new_token = STORE.login(email, password, otp)
            if ok:
                info = STORE.account_info(email)
                self.send_json({"ok": True, "token": new_token,
                                "email": norm_email(email), **info})
            else:
                self.send_json({"ok": False,
                                "error": "ইমেইল/পাসওয়ার্ড/OTP মেলেনি।"}, 401)
        elif path == "/api/auth/me":
            found = STORE.session_email(token)
            info = STORE.account_info(found) if found else {}
            self.send_json({"ok": bool(found), "email": found, **info})
        elif path == "/api/auth/logout":
            STORE.logout(token)
            self.send_json({"ok": True})
        elif path == "/api/auth/telegram-status":
            found = STORE.telegram_status(body.get("telegram_id"))
            self.send_json({"ok": bool(found), "email": found})
        elif path == "/api/auth/link-telegram":
            ok = STORE.link_telegram(token, body.get("telegram_id"))
            self.send_json({"ok": ok}, 200 if ok else 400)
        else:
            self.send_json({"error": "not found"}, 404)


def main():
    port = int(os.environ.get("PORT", "10000"))
    print(f"Mahadi Ai backend on 0.0.0.0:{port} version={VERSION} "
          f"bot_import_ok={bool(_bot)} {_bot_import_error}", flush=True)
    if _bot and os.environ.get("TELEGRAM_BOT_TOKEN"):
        threading.Thread(target=_bot.setup_bot_profile, daemon=True).start()
    ThreadingHTTPServer(("0.0.0.0", port), Handler).serve_forever()


if __name__ == "__main__":
    main()
