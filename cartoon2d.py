#!/usr/bin/env python3
"""Voice + skill file -> real 2D animated cartoon video (agent feature).

The uploaded skill file is read as TEXT ONLY (style hints: palette,
ratio, setting, captions). Nothing in it is ever executed.
Animation is code-drawn frame by frame (PIL): bean-head characters
bob/walk/blink/talk (mouth follows voice amplitude), parallax
background, scene changes every few seconds, Bangla captions timed
to transcript phrases, Galada title pop. Voice is used unchanged;
a soft synthesized music bed sits well under it.
"""
import io, math, os, re, subprocess, tempfile, unicodedata, wave, zipfile
import numpy as np
from PIL import Image, ImageDraw, ImageFont

INK = (27, 26, 34)
DEFAULT_PALETTE = [(246,241,231),(200,100,59),(242,169,0),(179,32,42),(31,122,116),(217,184,143),(30,42,74)]
SCENES = [  # sky top, sky bottom, ground, accent
    ((86,170,230),(196,232,250),(86,176,90),(242,169,0)),     # day village
    ((250,140,80),(255,214,165),(120,160,80),(179,32,42)),    # sunset
    ((18,28,74),(62,80,150),(38,80,70),(242,220,140)),        # night
    ((64,190,190),(205,245,235),(240,200,120),(200,100,59)),  # teal market
    ((150,110,220),(235,205,255),(90,150,110),(255,120,160)), # purple dream
    ((70,150,90),(215,245,205),(60,130,70),(242,169,0)),      # green field
]
FONTS = {"galada":"~/.fonts/Galada-Regular.ttf","hind":"~/.fonts/HindSiliguri-Bold.ttf",
         "baloo":"~/.fonts/BalooDa2-Bold.ttf","tiro":"~/.fonts/TiroBangla-Regular.ttf"}

def _ffmpeg():
    import shutil
    b = os.environ.get("FFMPEG_BIN") or shutil.which("ffmpeg")
    if b: return b
    try:
        import imageio_ffmpeg; return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception: return "ffmpeg"

def _font(name, size):
    base = os.path.dirname(os.path.abspath(__file__))
    repo_font = os.path.join(base, "fonts", os.path.basename(FONTS.get(name, FONTS["galada"])))
    p = repo_font if os.path.exists(repo_font) else os.path.expanduser(FONTS.get(name, FONTS["galada"]))
    try:
        return ImageFont.truetype(p, size, layout_engine=ImageFont.Layout.RAQM)
    except Exception:
        return ImageFont.truetype(p, size)

def parse_skill(text):
    """Extract style hints from skill text. Text only, never executed."""
    t = (text or "")[:60000]
    low = t.lower()
    hexes = re.findall(r"#([0-9a-fA-F]{6})\b", t)
    palette = []
    for h in hexes[:8]:
        c = tuple(int(h[i:i+2], 16) for i in (0, 2, 4))
        if c not in palette and sum(c) > 60:  # skip near-black ink
            palette.append(c)
    ratio = "16:9" if ("16:9" in t or "landscape" in low) else "9:16"
    captions = not re.search(r"no captions|no subtitles|ক্যাপশন (নয়|না|ছাড়া)|সাবটাইটেল (নয়|না)", low)
    setting = "village"
    for key, words in [("city",("city","শহর","ঢাকা")),("school",("school","স্কুল","মাদ্রাসা")),
                       ("mosque",("mosque","মসজিদ","মাহফিল")),("market",("market","বাজার","দোকান")),
                       ("river",("river","নদী","নৌকা")),("night",("night","রাত","horror","ভূত"))]:
        if any(w in low for w in words):
            setting = key; break
    title = ""
    m = re.search(r"^#\s+(.{3,60})$", t, re.M)
    if m: title = m.group(1).strip()
    return {"palette": palette or DEFAULT_PALETTE, "ratio": ratio,
            "captions": captions, "setting": setting, "title": title,
            "chars": len(t)}

def extract_skill_text(data, filename=""):
    """Read .md/.txt skill, or text files inside a .zip. Never executes."""
    name = (filename or "").lower()
    if name.endswith(".zip") or data[:2] == b"PK":
        out = []
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            for info in z.infolist()[:60]:
                fn = info.filename.lower()
                if info.file_size > 300000: continue
                if fn.endswith((".md", ".txt", ".json", ".yaml", ".yml")):
                    try: out.append(z.read(info).decode("utf-8", "ignore"))
                    except Exception: pass
                if sum(len(x) for x in out) > 60000: break
        return "\n".join(out)[:60000]
    return data.decode("utf-8", "ignore")[:60000]

def _phrases(transcript, duration):
    words = (transcript or "").split()
    if not words: return []
    chunks, cur = [], []
    for w in words:
        cur.append(w)
        if len(cur) >= 7 or w.endswith(("।", ".", "?", "!")):
            chunks.append(" ".join(cur)); cur = []
    if cur: chunks.append(" ".join(cur))
    total = sum(max(1, len(c)) for c in chunks)
    segs, t = [], 0.0
    for c in chunks:
        d = duration * max(1, len(c)) / total
        segs.append((t, t + d, c)); t += d
    return segs

def _wrap(draw, text, font, max_w):
    lines, cur = [], ""
    for w in text.split():
        trial = (cur + " " + w).strip()
        if cur and draw.textlength(trial, font=font, language="bn") > max_w:
            lines.append(cur); cur = w
        else: cur = trial
    if cur: lines.append(cur)
    return lines[:3]

def _character(d, cx, ground, s, t, phase, outfit, skin, mouth, gesture, flip=1):
    """Bean-head 2D character: bob, walk legs, swinging arms, blink, talk."""
    bob = abs(math.sin(t * 5 + phase)) * 10 * s
    lean = math.sin(t * 2.2 + phase) * 4 * s
    hip_y = ground - 150 * s - bob
    head_r = 62 * s
    head_cy = hip_y - 118 * s
    cx = cx + lean
    # legs (walk cycle)
    for i, ph in enumerate((0, math.pi)):
        swing = math.sin(t * 5 + phase + ph) * 34 * s
        lift = max(0, math.cos(t * 5 + phase + ph)) * 16 * s
        foot = (cx + swing, ground - lift)
        knee = (cx + swing * 0.4, (hip_y + ground) / 2 - lift * 0.4)
        d.line([cx + (14*s if i else -14*s), hip_y, knee[0], knee[1], foot[0], foot[1]], fill=INK, width=int(15*s))
        d.ellipse([foot[0]-16*s, foot[1]-8*s, foot[0]+20*s, foot[1]+8*s], fill=INK)
    # body
    d.rounded_rectangle([cx-52*s, hip_y-92*s, cx+52*s, hip_y+16*s], radius=int(34*s),
                        fill=outfit, outline=INK, width=int(5*s))
    d.rectangle([cx-52*s, hip_y-8*s, cx+52*s, hip_y+8*s], fill=tuple(max(0,c-45) for c in outfit))
    # arms by gesture cycle
    for side in (-1, 1):
        sh = (cx + side*48*s, hip_y - 74*s)
        if gesture == 0:      # wave (right arm up)
            ang = -2.4 + math.sin(t*9)*0.45 if side == flip else 0.7
        elif gesture == 1:    # both up, excited
            ang = side * -2.5 + math.sin(t*7+side)*0.25
        elif gesture == 2:    # point forward
            ang = -1.5 if side == flip else 0.8
        else:                 # swing while walking
            ang = math.sin(t*5+phase+(0 if side<0 else math.pi))*0.55 + side*0.25
        hand = (sh[0] + math.sin(ang)*86*s* (1 if side>0 else -1) * (1 if gesture!=0 or side!=flip else 1),
                sh[1] + math.cos(ang)*86*s if gesture==3 else sh[1] - abs(math.cos(ang))*0 + ( -70*s if gesture in (0,1) and (side==flip or gesture==1) else 66*s))
        if gesture == 2 and side == flip:
            hand = (sh[0] + flip*92*s, sh[1] - 6*s)
        elbow = ((sh[0]+hand[0])/2 + side*10*s, (sh[1]+hand[1])/2 + 12*s)
        d.line([sh, elbow, hand], fill=INK, width=int(14*s))
        d.ellipse([hand[0]-13*s, hand[1]-13*s, hand[0]+13*s, hand[1]+13*s],
                  fill=skin, outline=INK, width=int(4*s))
    # head
    d.ellipse([cx-head_r, head_cy-head_r*1.08, cx+head_r, head_cy+head_r*1.08],
              fill=skin, outline=INK, width=int(5*s))
    # cap/hair
    d.pieslice([cx-head_r, head_cy-head_r*1.22, cx+head_r, head_cy-head_r*0.1],
               180, 360, fill=tuple(max(0,c-70) for c in outfit), outline=INK, width=int(4*s))
    blink = (t + phase) % 3.4 < 0.13
    for side in (-1, 1):
        ex, ey = cx + side*24*s, head_cy - 8*s
        if blink:
            d.line([ex-11*s, ey, ex+11*s, ey], fill=INK, width=int(5*s))
        else:
            d.ellipse([ex-12*s, ey-15*s, ex+12*s, ey+15*s], fill=(255,255,255), outline=INK, width=int(3*s))
            px = ex + math.sin(t*1.7+phase)*4*s
            d.ellipse([px-6*s, ey-7*s, px+6*s, ey+7*s], fill=INK)
        d.arc([ex-14*s, ey-30*s, ex+14*s, ey-8*s], 200, 340, fill=INK, width=int(5*s))  # brow
    # nose + cheeks
    d.line([cx, head_cy+4*s, cx+5*s, head_cy+16*s], fill=INK, width=int(4*s))
    for side in (-1, 1):
        d.ellipse([cx+side*40*s-13*s, head_cy+16*s, cx+side*40*s+13*s, head_cy+34*s],
                  fill=(245,160,140))
    # mouth follows voice amplitude
    mo = 4 + mouth * 30
    d.ellipse([cx-17*s, head_cy+30*s-mo/2*s, cx+17*s, head_cy+30*s+mo/2*s],
              fill=(120,30,40), outline=INK, width=int(4*s))
    if mouth < 0.08:
        d.arc([cx-20*s, head_cy+18*s, cx+20*s, head_cy+48*s], 15, 165, fill=INK, width=int(5*s))

def _background(d, W, H, t, scene, setting, palette):
    top, bot, ground_c, accent = scene
    for y in range(0, H, 8):
        k = y / H
        c = tuple(int(top[i] + (bot[i]-top[i]) * k) for i in range(3))
        d.rectangle([0, y, W, y+8], fill=c)
    # sun / moon with rays, drifting clouds, birds
    sx, sy = W*0.82, H*0.13
    for i in range(12):
        a = i * math.pi/6 + t*0.25
        d.line([sx+math.cos(a)*58, sy+math.sin(a)*58, sx+math.cos(a)*82, sy+math.sin(a)*82],
               fill=accent, width=7)
    d.ellipse([sx-52, sy-52, sx+52, sy+52], fill=accent, outline=INK, width=4)
    for i in range(5):
        cx = ((i*263 - t*22*(1+i*0.22)) % (W+260)) - 130
        cy = 70 + i*58 + math.sin(t*0.8+i)*8
        for dx, dy, r in ((-46,8,34),(0,-8,46),(48,8,36)):
            d.ellipse([cx+dx-r, cy+dy-r*0.62, cx+dx+r, cy+dy+r*0.62], fill=(255,255,255))
    for i in range(4):
        bx = ((i*197 + t*46) % (W+120)) - 60
        by = 120 + i*44 + math.sin(t*3+i*2)*10
        flap = math.sin(t*10+i)*9
        d.arc([bx-20, by-flap, bx, by+12], 200, 330, fill=INK, width=4)
        d.arc([bx, by-flap, bx+20, by+12], 210, 340, fill=INK, width=4)
    if sum(top) < 220:
        for i in range(70):
            sx2 = (i*137) % W; sy2 = (i*89) % int(H*0.5)
            r = 2 + (i % 3) + (1 if math.sin(t*4+i) > 0.6 else 0)
            d.ellipse([sx2-r, sy2-r, sx2+r, sy2+r], fill=(255,246,200))
    horizon = int(H*0.64)
    # parallax hills + houses/trees (setting flavour)
    for layer, (col, speed, amp) in enumerate([
            (tuple(min(255,c+38) for c in ground_c), 9, 46),
            (ground_c, 20, 30)]):
        pts = []
        for x in range(0, W+40, 40):
            pts.append((x, horizon - amp - math.sin((x + t*speed)/150 + layer*2)*amp*0.55))
        d.polygon(pts + [(W, H), (0, H)], fill=col)
    for i in range(6):
        hx = ((i*231 - t*26) % (W+240)) - 120
        hy = horizon + 6 + (i % 3)*16
        if setting == "mosque" and i == 2:
            d.rectangle([hx-58, hy-74, hx+58, hy+34], fill=(246,241,231), outline=INK, width=4)
            d.pieslice([hx-52, hy-138, hx+52, hy-40], 180, 360, fill=palette[4 % len(palette)], outline=INK, width=4)
            d.rectangle([hx+74, hy-150, hx+94, hy+34], fill=(246,241,231), outline=INK, width=4)
            d.polygon([(hx+70,hy-150),(hx+98,hy-150),(hx+84,hy-186)], fill=palette[4 % len(palette)], outline=INK)
        elif setting in ("city", "school", "market"):
            bh = 90 + (i*37) % 90
            d.rectangle([hx-44, hy-bh, hx+44, hy+34], fill=palette[i % len(palette)], outline=INK, width=4)
            for wy in range(int(hy-bh+16), int(hy+18), 30):
                for wx in (-26, 2):
                    d.rectangle([hx+wx, wy, hx+wx+18, wy+18], fill=(255,240,180), outline=INK, width=2)
        else:
            d.rectangle([hx-48, hy-56, hx+48, hy+34], fill=(246,241,231), outline=INK, width=4)
            d.polygon([(hx-60,hy-56),(hx+60,hy-56),(hx,hy-108)], fill=palette[(i+1) % len(palette)], outline=INK)
            d.rectangle([hx-13, hy-18, hx+13, hy+34], fill=(120,80,50), outline=INK, width=3)
    for i in range(7):
        tx = ((i*173 - t*38) % (W+160)) - 80
        ty = horizon + 66 + (i % 3)*30
        d.rectangle([tx-7, ty-52, tx+7, ty+8], fill=(110,74,44))
        sway = math.sin(t*2+i)*5
        for dx, dy, r in ((-30,-66,34),(0,-92,42),(30,-66,34)):
            d.ellipse([tx+dx+sway-r, ty+dy-r, tx+dx+sway+r, ty+dy+r],
                      fill=(44,140,70), outline=INK, width=3)
    # ground path + flowers
    d.rectangle([0, int(H*0.86), W, H], fill=tuple(max(0,c-26) for c in ground_c))
    for i in range(26):
        fx = ((i*97 - t*55) % (W+40)) - 20
        fy = H*0.885 + (i*53) % int(H*0.1)
        d.ellipse([fx-6, fy-6, fx+6, fy+6], fill=palette[i % len(palette)])
    return horizon

def _music_wav(path, duration):
    sr = 22050
    n = int(duration * sr)
    t = np.arange(n) / sr
    chords = [(261.6,329.6,392.0),(220.0,261.6,329.6),(174.6,220.0,261.6),(196.0,246.9,293.7)]
    out = np.zeros(n)
    seg = 2.0
    for i in range(int(duration/seg)+1):
        a, b = int(i*seg*sr), min(n, int((i+1)*seg*sr))
        if a >= n: break
        env = np.minimum(1, np.minimum((t[a:b]-i*seg)/0.25, ((i+1)*seg-t[a:b])/0.35))
        for f in chords[i % 4]:
            out[a:b] += np.sin(2*np.pi*f*t[a:b]) * 0.33 * np.clip(env, 0, 1)
        out[a:b] += np.sin(2*np.pi*chords[i % 4][0]/2*t[a:b]) * 0.22  # bass
    out = np.clip(out * 0.5, -0.9, 0.9)
    with wave.open(path, "wb") as w:
        w.setnchannels(1); w.setsampwidth(2); w.setframerate(sr)
        w.writeframes((out * 32767).astype("<i2").tobytes())

def make_cartoon(voice_bytes, skill_text="", transcript="", title="", progress=None):
    """Return (mp4_bytes, seconds, info_dict)."""
    info = parse_skill(skill_text)
    W, H = (1280, 720) if info["ratio"] == "16:9" else (720, 1280)
    fps = 24
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "voice.in"); open(src, "wb").write(voice_bytes)
        wav = os.path.join(td, "voice.wav")
        subprocess.run([_ffmpeg(),"-v","error","-y","-i",src,"-ar","16000","-ac","1",wav],
                       check=True, timeout=120)
        with wave.open(wav) as w:
            dur = min(w.getnframes() / w.getframerate(), 180.0)
            raw = np.frombuffer(w.readframes(w.getnframes()), dtype="<i2").astype(np.float32)/32768
        if dur < 1.0: raise ValueError("voice too short")
        # amplitude envelope per frame (mouth sync)
        per = int(16000/fps)
        amp = np.array([np.sqrt(np.mean(raw[i*per:(i+1)*per]**2)) if i*per < len(raw) else 0
                        for i in range(int(dur*fps)+1)])
        amp = np.clip(amp / (np.percentile(amp, 92) + 1e-6), 0, 1)
        segs = _phrases(transcript, dur)
        title = (title or info["title"] or "আমার কার্টুন").strip()[:60]
        music = os.path.join(td, "music.wav"); _music_wav(music, dur)
        out = os.path.join(td, "out.mp4")
        cmd = [_ffmpeg(),"-v","error","-y","-f","rawvideo","-pix_fmt","rgb24",
               "-s",f"{W}x{H}","-r",str(fps),"-i","-","-i",src,"-i",music,
               "-filter_complex","[1:a]aresample=44100[v];[2:a]volume=0.13[m];"
               "[v][m]amix=inputs=2:duration=first:normalize=0[a]",
               "-map","0:v","-map","[a]","-t",f"{dur:.2f}","-c:v","libx264",
               "-preset","veryfast","-crf","20","-pix_fmt","yuv420p",
               "-c:a","aac","-b:a","128k","-movflags","+faststart",out]
        proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stderr=subprocess.PIPE)
        pal = info["palette"]
        hero_c = pal[0]; friend_c = next((c for c in pal[1:]+DEFAULT_PALETTE if c != hero_c), (31,122,116))
        cap_font = _font("hind", 40 if W < H else 36)
        total = int(dur * fps)
        try:
            for f in range(total):
                t = f / fps
                scene = SCENES[int(t // 4.5) % len(SCENES)]
                img = Image.new("RGB", (W, H), scene[1])
                d = ImageDraw.Draw(img, "RGBA")
                _background(d, W, H, t, scene, info["setting"], pal)
                ground = int(H * 0.885)
                s = 1.5 if W < H else 0.95
                gesture = int(t // 3.2) % 4
                mouth = float(amp[min(f, len(amp)-1)])
                # friend reacts (smaller mouth), hero talks
                _character(d, W*0.70, ground, s*0.92, t, 2.1, friend_c,
                           (240,196,160), mouth*0.25 if gesture==1 else 0.03,
                           (gesture+2) % 4, flip=-1)
                _character(d, W*0.34, ground, s, t, 0.0, hero_c,
                           (246,205,170), mouth, gesture, flip=1)
                # title pop (first 2.6s, spring scale)
                if t < 2.6:
                    k = min(1.0, t/0.45); scale = 0.6 + 0.4*(1-(1-k)**3) + math.sin(k*9)*0.03*(1-k)
                    tf = _font("galada", max(20, int(64*scale)))
                    tw = d.textlength(title, font=tf, language="bn")
                    x, y = (W-tw)/2, H*0.055
                    d.rounded_rectangle([x-26, y-14, x+tw+26, y+92*scale], radius=26,
                                        fill=(27,26,34,215))
                    d.text((x, y), title, font=tf, fill=(255,214,90), language="bn")
                # captions timed to phrases
                if info["captions"] and segs:
                    cur = next((c for a, b, c in segs if a <= t < b), "")
                    if cur:
                        lines = _wrap(d, cur, cap_font, W-110)
                        bh = len(lines)*52 + 30
                        y0 = H - bh - 26
                        d.rounded_rectangle([34, y0, W-34, H-26], radius=24, fill=(0,0,0,185))
                        for i, ln in enumerate(lines):
                            lw = d.textlength(ln, font=cap_font, language="bn")
                            d.text(((W-lw)/2, y0+16+i*52), ln, font=cap_font,
                                   fill=(255,255,255), language="bn")
                proc.stdin.write(img.tobytes())
                if progress and f % (fps*5) == 0:
                    progress(int(f*100/total))
        finally:
            proc.stdin.close()
        err = proc.stderr.read().decode("utf-8", "ignore")
        if proc.wait() != 0:
            raise RuntimeError("ffmpeg render failed: " + err[-400:])
        data = open(out, "rb").read()
    info.update({"seconds": round(dur, 1), "width": W, "height": H,
                 "phrases": len(segs), "title": title})
    return data, dur, info
