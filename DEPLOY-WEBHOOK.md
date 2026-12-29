# Mahadi Ai bot → Render free webhook (prepared 29 Dec 2026, NOT live yet)

Mahadi chose: "বটটা আমার Render অ্যাকাউন্টে free webhook-এ নাও,
১ মিনিট দেরি মেনে নিলাম". Local polling bot keeps running until the
webhook reply path is verified live. Do NOT setWebhook before step 3.

## Architecture (one free service)
Existing free Python web service `mahadi-ai-app`
(https://mahadi-ai-app.onrender.com) now also imports `bot.py` and
serves `POST /telegram/webhook` (secret-token checked, update handled
in a thread, 200 returned at once, duplicate update_ids ignored).
Mini App + auth stay in the same service. No second instance, no cost.
Free instance sleeps when idle: first message can take ~1 minute
(Mahadi accepted). Bot state in DATA_DIR=/tmp/mahadi-bot-data —
EPHEMERAL: users/credits/points/follow-confirmations/settings reset
on redeploy/restart; reminders die on sleep/restart.

## Files to upload to repo mmhhxxx0006-tech/mahadi-ai-app (public)
New/changed only; never upload *.json user data, *.bak*, admin/.
- server.py (webhook + health version marker `webhook-v1`)
- bot.py, cartoon2d.py, edge_tts_helper.py, skills.json (44 KB, 106
  skill names/descriptions only, no secrets/user data)
- fonts/Galada-Regular.ttf, TiroBangla-Regular.ttf, Atma-Bold.ttf,
  HindSiliguri-Bold.ttf, BalooDa2-Bold.ttf, BalooDa2-ExtraBold.ttf
- mahadi-ai-binance-nft-package.zip
- requirements.txt (Pillow, numpy, edge-tts, yt-dlp, imageio-ffmpeg)
- render.yaml, .gitignore, DEPLOY-WEBHOOK.md
Promo codes are sha256-hashed in bot.py — plain code is only in the
Telegram channel post, not in bot/app/repo. Secret scan clean 29 Dec.

## Step 1 — Bertie: upload files via Mahadi's logged-in browser
Replace/add the files above in the repo (fresh file grant each time),
commit to main, wait for Render auto-deploy, then check
https://mahadi-ai-app.onrender.com/api/health shows
"version":"webhook-v1" and "bot_import_ok":true
("bot_webhook" stays false until env vars are set — expected).
Local polling bot is untouched and still answering meanwhile.

## Step 2 — Mahadi: env vars in Render dashboard, ONE AT A TIME
Render → mahadi-ai-app → Environment → Add variable → Save.
Never send any value in chat. Bertie checks names present only.
1. TELEGRAM_BOT_TOKEN — his bot token from BotFather (@BotFather →
   /mybots → @mahadiai_bot → API Token). REQUIRED.
2. WEBHOOK_SECRET — any long random text he invents (letters/numbers,
   no spaces); Bertie needs the SAME value for setWebhook, so Mahadi
   either tells Bertie this one (it is not a provider key) or Bertie
   generates it and Mahadi pastes it. REQUIRED.
3. GEMINI_API_KEY — his Gemini key from Google AI Studio (the one he
   created himself; NOT any key pasted in chat before). REQUIRED for
   chat/image/music/deep search; without it only local fallback.
4. ADMIN_IDS — his Telegram ID (not secret; enables /admin).
5. GROQ_API_KEY — optional, voice-message transcription.
6. ELEVENLABS_API_KEY — optional, ElevenLabs voice/clone (key
   permissions Text to Speech/Voices/User/Cloning must be ON).
DATA_DIR, MINIAPP_URL, AUTH_DATA_FILE, CORS_ORIGIN are in render.yaml.
SMTP_* stays unset unless he later adds Gmail App Password himself.

## Step 3 — Bertie: switch webhook on (only after health bot_webhook=true)
Call setWebhook with url=https://mahadi-ai-app.onrender.com/telegram/webhook,
secret_token=WEBHOOK_SECRET value, drop_pending_updates=false.
From this moment Telegram stops feeding local polling (getUpdates
conflicts) — local bot must be stopped right after verification.

## Step 4 — Verify reply path (not just process/health)
Mahadi sends /start in @mahadiai_bot as a fresh user: follow gate
must appear (no login gate); tap ✅ আমি ফলো করেছি → menu; one chat
message → Gemini reply; /points → balance; promo option shows
channel-copy text and no code. First reply may take ~1 min (sleep).

## Step 5 — Only after step 4 passes: retire local bot
Stop local bot.py/admin/miniapp, disable Muse cron
`mahadi-bot-watchdog` and the systemd watchdog timer, so nothing
restarts polling and fights the webhook. Keep ~/workspace/telegram-bot
as backup/source. Rollback if needed: deleteWebhook + restart local
polling + re-enable watchdog.

## Known degradation on Render free (512 MB, ephemeral, sleeps)
- State resets (above); in-memory pending modes/history lost on sleep.
- Reminders: thread sleep — lost if instance sleeps/restarts.
- Cartoon/clip/slideshow/voice humanize: ffmpeg via imageio-ffmpeg
  (no ffprobe; duration parsed from ffmpeg banner), CPU/RAM small —
  long renders may be slow or OOM; 3-min cartoon is the risky one.
- YouTube clip: yt-dlp pip package; YouTube may block datacenter IP.
- Voice: edge-tts pip; gTTS fallback needs internet (ok). ElevenLabs
  only if key+permissions set. Local faster-whisper fallback absent —
  transcription needs GROQ_API_KEY.
- Poster/captions: bundled Bangla fonts in fonts/; Pillow Raqm shaping
  depends on the wheel (check first poster; conjuncts may break if
  Raqm missing).
- Gemini/Nano Banana/Omni limits unchanged (429 = honest fallback,
  Omni paid tier). No other language brain (Gemini-only rule kept).

## Time estimate for remaining steps
Upload+deploy+health check ~15-25 min; env vars with Mahadi ~10-20 min
(one at a time); setWebhook+verify+retire local ~10 min.
