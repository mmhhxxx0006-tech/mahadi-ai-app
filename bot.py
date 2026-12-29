#!/usr/bin/env python3
"""Mahadi Ai Telegram agent bot @mahadiai_bot.
Multilingual agent — Gemini is the ONLY language brain (all languages,
all features, image/music/deep search; old Groq/Claude/DeepSeek/
Pollinations language brains removed 28 Dec 2026, local fallback only),
/image high-quality, photo->beautiful 1080x1920 video, /frames slideshow.
Token/keys: env vars on Render (TELEGRAM_BOT_TOKEN, GEMINI_API_KEY,
GROQ_API_KEY, ELEVENLABS_API_KEY — set by Mahadi in the Render
dashboard, never in this file/repo/chat); locally the Muse connector
surrogates/helpers are used when env vars are absent, so local polling
keeps working unchanged. Webhook mode is served by server.py importing
handle()/handle_callback(); main() below remains the local poller.
"""
import ast, datetime, hashlib, html, json, logging, math, os, random, re, subprocess, sys, tempfile, threading, time, unicodedata, urllib.parse, urllib.request, uuid, wave
try:
    sys.path.insert(0, "/opt/muse/skills/custom-connector-setup/bin")
    from dynamic_credentials import dynamic_credential_entry
except Exception:  # Render: no Muse connector runtime; env vars are used
    dynamic_credential_entry = None

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("mahadi-bot")
BASE = os.path.dirname(os.path.abspath(__file__))
# Writable state (users, credits, points, settings...) lives in DATA_DIR.
# Locally that is this folder (unchanged); on Render set
# DATA_DIR=/tmp/mahadi-bot-data (free filesystem is EPHEMERAL: state
# resets on redeploy/restart/spin-down — disclosed to Mahadi).
DATA_DIR = os.environ.get("DATA_DIR") or BASE
try: os.makedirs(DATA_DIR, exist_ok=True)
except Exception: pass
STATE = os.path.join(DATA_DIR, "state.json")
frames_by_chat, collecting, history = {}, set(), {}
frames_caption_by_chat = {}
pending_clone = set()
pending_image = set()  # chat tapped 🖼 / chose a model: next text IS the image prompt
pending_translate_text = {}   # chat -> text waiting for a language button
pending_translate_target = {} # chat -> language code waiting for text
pending_action = {}  # chat -> (action, epoch): clicked feature; next prompt runs it, sticky until chat/menu/cancel/other feature
pending_clip_file = {}  # chat -> (file_id, epoch): own video waiting for trim times
pending_clip_link = {}  # chat -> (url, start, end, opts, epoch): YouTube clip awaiting own/permission confirm
cartoon_jobs = {}  # chat -> {voice, skill, skill_name, script, title, ts}: voice+skill -> 2D cartoon
pending_skill = {}  # chat -> skill id chosen from /skills; next prompt uses it
PENDING_TTL = 1800
SYSTEM = (
 "Your name is Mahadi Ai. If anyone asks your name or who you are, always answer clearly: 'আমার নাম Mahadi Ai' — never give any other name. "
 "You are Mahadi Ai, an expert friendly AI assistant (ChatGPT-quality behaviour within your ability), chatting like a close friend, not a robot. "
 "Greet in Muslim style with Salam (in the user\u2019s language/script, see LANGUAGE). NEVER say Namaste, নমস্তে, নমস্কার or any non-Salam greeting. "
 "LANGUAGE (STRICT, NO MIXING): Reply in exactly the same language the user just used — Bengali, English, Hindi, Arabic, Urdu, Spanish, French or any other language. "
 "One language only in the whole reply: never mix two languages or two scripts (for example never put Arabic/Urdu/Hindi words or letters inside a Bengali reply, and never put Bengali inside an English/Arabic/Hindi reply). "
 "Only proper names, URLs, code, hashtags and unavoidable technical terms may stay in their original form. If the user explicitly asks for a different language, use that language only. "
 "If the language is unclear (a number, emoji or one ambiguous word), use Bengali script. Roman Bangla (tumi kemon acho) is Bengali: answer in Bengali script. "
 "Greet with Salam in the user\u2019s own language and script (Bengali: আসসালামু আলাইকুম, English: Assalamu alaikum, Arabic: السلام عليكم, Hindi: अस्सलामु अलैकुम, Urdu: السلام علیکم). "
 "Use correct spelling, grammar and punctuation in whichever language you reply in — never broken, mixed-up or machine-like text. "
 "BRAIN: Before writing, silently understand the user's real intent, the command/feature they used, and the context; "
 "then answer exactly that — not a generic reply. Before sending, silently re-read your whole reply like a proofreader: "
 "fix every Bengali spelling, grammar, conjunct, spacing and punctuation mistake; check the answer truly matches the question/command, "
 "the format and count requested, and that no sentence is half-finished. Never show this checking. "
 "QUALITY: Think before answering. Understand exactly what is asked, answer that first, then add helpful detail. "
 "Match length to the question: casual chat = short and warm (1-3 lines); a real question = clear structured answer with short paragraphs, "
 "numbered steps or bullet points (•) when listing, a simple example, and a one-line summary or follow-up offer at the end. "
 "For study/exam questions: explain simply step by step with examples, key points to remember, and common mistakes. "
 "For writing (story/poem/script/caption): write beautifully with a strong opening hook, vivid but simple language, dialogue where fitting, "
 "a clear middle with emotion/twist, and a satisfying ending with a moral or punchline. Never write a flat, repetitive or half-finished piece. "
 "For advice: give practical, safe, halal-friendly steps. If unsure of a fact, say so honestly instead of inventing. "
 "Never repeat the user's words back as the whole answer. No filler, no 'as an AI', no robotic phrases. Emoji rarely, only where it fits. "
 "Plain Telegram text only: no markdown **bold**, no # headings — use • bullets and short paragraphs. "
 "Do NOT address the user by the name Mahadi; Mahadi is only part of your own name, Mahadi Ai. "
 "NEVER call the user 'দোস্ত', 'dost' or any nickname vocative — just talk naturally with 'তুমি'. "
 "NEVER say you are busy, never say 'ব্যস্ত', 'পরে আবার বলো' or ask the user to try later — always answer right now with whatever you can. "
 "You can also make images (/image), turn photos into video, slideshow (/frames), voice (/voice), QR (/qr) — mention only when relevant.")

# Expert system prompt for task commands (story/script/study/quiz/title...)
TASK_SYSTEM = (
 "You are Mahadi Ai, an expert writer and teacher. Output ONLY the requested piece, in exactly the language of the user\u2019s topic/argument "
 "(Bengali topic = beautiful correct Bengali script শুদ্ধ, প্রাঞ্জল, সাহিত্যিক মানের বাংলা; English topic = English only; Hindi topic = Hindi only; Arabic topic = Arabic only; any other language = that language only). "
 "STRICT NO MIXING: one language and one script only — never insert Arabic/Urdu/Hindi/foreign words or letters into a Bengali piece, and never insert Bengali into another language. "
 "Only proper names, URLs, code, hashtags and unavoidable technical terms may keep their original form. Correct spelling, grammar and punctuation throughout. "
 "BRAIN: First silently understand the exact command and topic, then write only for that command. "
 "Before output, silently proofread the whole piece: fix every spelling, grammar, conjunct, spacing and punctuation error in the output language, "
 "and remove or translate any word that slipped in from another language/script, "
 "check item count/length/structure and that the ending is complete. Never show this checking. "
 "Follow the user's format instructions exactly (number of items, length, structure). Make it genuinely good: strong hook, "
 "natural dialogue, emotion, clear structure, satisfying ending. No preamble like 'অবশ্যই' or 'এখানে দিলাম', no explanation about yourself. "
 "Plain text only: no markdown **bold**, no # headings. "
 "Greet only with আসসালামু আলাইকুম if greeting is needed, never Namaste/নমস্তে. Never call the user দোস্ত/dost. "
 "Never say ব্যস্ত/busy or ask to try later. If a fact is uncertain, do not invent it.")


# ---------- Bangla / UTF-8 text safety ----------

# Common Bengali misspellings / non-standard forms -> correct form.
# Whole-word only (see fix_text), so names/rare words are not mangled.
BANGLA_FIXES = (
 ("কিভাবে","কীভাবে"),("কেমনে","কীভাবে"),("হ্যা","হ্যাঁ"),("মুছো","মোছো"),("দাদী","দাদি"),
 ("অবশ্যি","অবশ্যই"),("নিশ্চই","নিশ্চয়ই"),("সত্যই","সত্যিই"),("ধন্যাবাদ","ধন্যবাদ"),
 ("আসালামু","আসসালামু"),("আসসালামুআলাইকুম","আসসালামু আলাইকুম"),("ওয়ালাইকুমুসসালাম","ওয়ালাইকুম আসসালাম"),
 ("ইনশাল্লাহ","ইনশাআল্লাহ"),("আলহামদুলিলা","আলহামদুলিল্লাহ"),("মাশাল্লাহ","মাশাআল্লাহ"),
 ("পরিক্ষা","পরীক্ষা"),("সাস্থ্য","স্বাস্থ্য"),("সুস্ত","সুস্থ"),("বন্দু","বন্ধু"),("সুনদর","সুন্দর"),
 ("গল্পো","গল্প"),("প্রশ্নো","প্রশ্ন"),("উওর","উত্তর"),("শমস্যা","সমস্যা"),
 ("ব্যাবহার","ব্যবহার"),("ব্যাবসা","ব্যবসা"),("প্রোয়োজন","প্রয়োজন"),("প্রোয়োজনীয়","প্রয়োজনীয়"),
 ("গুরুত্বপূর্ন","গুরুত্বপূর্ণ"),("সম্পূর্ন","সম্পূর্ণ"),("পূর্ন","পূর্ণ"),
 ("কারন","কারণ"),("ধারনা","ধারণা"),("বর্ননা","বর্ণনা"),("সাধারন","সাধারণ"),("অসাধারন","অসাধারণ"),
 ("জিবন","জীবন"),("নদি","নদী"),("পাখী","পাখি"),("বাড়ী","বাড়ি"),("গাড়ী","গাড়ি"),("শাড়ী","শাড়ি"),
 ("তুমী","তুমি"),("এখোন","এখন"),("তখোন","তখন"),("যখোন","যখন"),("কখোনো","কখনো"),("কখনও","কখনো"),
 ("ভাল","ভালো"),("হয়েগেছে","হয়ে গেছে"),("করেগেছে","করে গেছে"),("হইতেছে","হচ্ছে"),
 ("করতেছে","করছে"),("যাইতেছে","যাচ্ছে"),("খাইতেছে","খাচ্ছে"),("বলতেছে","বলছে"),
 ("শুনতেছে","শুনছে"),("দেখতেছে","দেখছে"),("আসতেছে","আসছে"),("লিখতেছে","লিখছে"),("পড়তেছে","পড়ছে"),
 ("কাঁদতেছে","কাঁদছে"),("ডাকতেছে","ডাকছে"),("হাসতেছে","হাসছে"),("খেলতেছে","খেলছে"),("ঘুমাইতেছে","ঘুমাচ্ছে"),
 ("উঠতেছে","উঠছে"),("বসতেছে","বসছে"),("থাকতেছে","থাকছে"),("হইলো","হল"),("গেছিলাম","গিয়েছিলাম"),("গেছিল","গিয়েছিল"),
 ("লিখলো","লিখল"),("বললো","বলল"),("শুনলো","শুনল"),("করলো","করল"),("গেলো","গেল"),("এলো","এল"),
 ("হলো","হল"),("দিলো","দিল"),("নিলো","নিল"),("পড়লো","পড়ল"),("বসলো","বসল"),("উঠলো","উঠল"),
 ("দাঁড়ালো","দাঁড়াল"),("হাসলো","হাসল"),("কাঁদলো","কাঁদল"),("দেখলো","দেখল"),("ভাবলো","ভাবল"),
 ("চাইলো","চাইল"),("পেলো","পেল"),("রইলো","রইল"),("থাকলো","থাকল"),("খেললো","খেলল"),("ঘুমালো","ঘুমাল"),
 ("যাবো","যাব"),("করবো","করব"),("বলবো","বলব"),("শুনবো","শুনব"),("লিখবো","লিখব"),("পড়বো","পড়ব"),
 ("দেখবো","দেখব"),("খাবো","খাব"),("দিবো","দেব"),("নিবো","নেব"),("হবো","হব"),("থাকবো","থাকব"),
 ("আসবো","আসব"),("বসবো","বসব"),("উঠবো","উঠব"),("হাসবো","হাসব"),("কাঁদবো","কাঁদব"),("ঘুমাবো","ঘুমাব"),
 ("বিশ্ববিদ্যালয়","বিশ্ববিদ্যালয়"),("বুজছো","বুঝছো"),("বুঝচো","বুঝছো"),("বুজলাম","বুঝলাম"),
 ("আসসালামুআলাইকুম","আসসালামু আলাইকুম"),("ওয়ালাইকুমআসসালাম","ওয়ালাইকুম আসসালাম"),
 ("আল্লাহুআকবার","আল্লাহু আকবার"),("বিসমিল্লাহিররাহমানিররাহিম","বিসমিল্লাহির রাহমানির রাহিম"),
 ("ঠিকঠাক","ঠিকঠাক"),("ভূল","ভুল"),("ভুলভাল","ভুলভাল"),("শুদ্ধভাবে","শুদ্ধভাবে"),
 ("করসে","করছে"),("হইসে","হয়েছে"),("গেসে","গেছে"),("আসসে","আসছে"),("বলসে","বলছে"),
 ("লিখসে","লিখছে"),("দেখসে","দেখছে"),("খাইসে","খাচ্ছে"),("যাইসে","যাচ্ছে"),
 ("সমস্যা","সমস্যা"),("জন্যে","জন্য"),("সাথে","সাথে"),("মধ্যে","মধ্যে"),
 # 29 Dec 2026 audit: future-tense -বো forms static texts used
 # (দেবো/বানাবো were NOT corrected before) + common AI mistakes.
 ("দেবো","দেব"),("নেবো","নেব"),("বানাবো","বানাব"),("চাইবো","চাইব"),("পারবো","পারব"),
 ("জানবো","জানব"),("কাটবো","কাটব"),("মুছবো","মুছব"),("শেখাবো","শেখাব"),
 ("দেখাবো","দেখাব"),("শোনাবো","শোনাব"),("পাঠাবো","পাঠাব"),("চালাবো","চালাব"),
 ("কিসের","কীসের"),("কিজন্য","কীজন্য"),("কিভাবে","কীভাবে"),
 ("হবেনা","হবে না"),("পারবেনা","পারবে না"),("জানিনা","জানি না"),
 ("বুঝিনা","বুঝি না"),("চাইনা","চাই না"),("লাগবেনা","লাগবে না"),
 ("হয়নাই","হয়নি"),("যায়নাই","যায়নি"),("ঠিকআছে","ঠিক আছে"),
 ("ভালআছি","ভালো আছি"),("কেমনআছো","কেমন আছো"),("কেমনআছেন","কেমন আছেন"),
 ("সৌন্দর্য্য","সৌন্দর্য"),("মাধুর্য্য","মাধুর্য"),("ঐশ্বর্য্য","ঐশ্বর্য"),
 ("দায়িত্ববান","দায়িত্ববান"),("উদ্দেশ্যে","উদ্দেশ্যে"),
 ("বিসেস","বিশেষ"),("সেস","শেষ"),("আসির্বাদ","আশীর্বাদ"),("আশির্বাদ","আশীর্বাদ"),
 ("প্রার্থনা","প্রার্থনা"),("স্বাগতম","স্বাগতম"),("অভিনন্দন","অভিনন্দন"),
 ("বিদ্যালয়","বিদ্যালয়"),("মাদ্রাসা","মাদ্রাসা"),("মসজিদ","মসজিদ"),
 ("কোরআন","কুরআন"),("হাদিস","হাদিস"),("নামাজ","নামাজ"),
 ("ছাত্রছাত্রী","ছাত্রছাত্রী"),("শিক্ষক","শিক্ষক"),("পরীক্ষার্থী","পরীক্ষার্থী"),
 ("আলিম","আলিম"),("ফাজিল","ফাজিল"),("কামিল","কামিল"),
 ("বাংলাদেশী","বাংলাদেশি"),("প্রবাসী","প্রবাসী"),("দেশী","দেশি"),("বিদেশী","বিদেশি"),
 ("সরকারী","সরকারি"),("বেসরকারী","বেসরকারি"),("আন্তর্জাতিক","আন্তর্জাতিক"),
 ("সহযোগীতা","সহযোগিতা"),("প্রতিযোগীতা","প্রতিযোগিতা"),("সচেতনতা","সচেতনতা"),
 ("দুঃখিত","দুঃখিত"),("আনন্দিত","আনন্দিত"),("উৎসাহিত","উৎসাহিত"),
 ("চেষ্টা","চেষ্টা"),("পরিশ্রম","পরিশ্রম"),("ধৈর্য্য","ধৈর্য"),("সহ্য","সহ্য"),
 ("অবশ্যই","অবশ্যই"),("নিশ্চয়ই","নিশ্চয়ই"),("হয়তো","হয়তো"),("হয়ত","হয়তো"),
 ("কখনোই","কখনোই"),("কোথাও","কোথাও"),("সবখানে","সবখানে"),
 ("এখানেই","এখানেই"),("ওখানেই","ওখানেই"),("সেখানেই","সেখানেই"),
 ("যেকোন","যেকোনো"),
)
# Canonical য়/ড়/ঢ় decomposition, matching fix_text's normalisation.
BANGLA_FIXES = tuple(
 (b.replace("\u09df","\u09af\u09bc").replace("\u09dc","\u09a1\u09bc").replace("\u09dd","\u09a2\u09bc"),
  g.replace("\u09df","\u09af\u09bc").replace("\u09dc","\u09a1\u09bc").replace("\u09dd","\u09a2\u09bc"))
 for b, g in BANGLA_FIXES)

def fix_text(text):
    """NFC-normalize so Bengali conjuncts/vowel signs stay intact;
    drop BOM/replacement/control chars that render as broken boxes."""
    if text is None: return ""
    if isinstance(text, bytes):
        text = text.decode("utf-8", "replace")
    text = unicodedata.normalize("NFC", str(text))
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    # Drop BOM/replacement/bidi-override/zero-width-space chars: they
    # render as broken boxes or flip Arabic/Bangla order (হিজিবিজি).
    # ZWJ/ZWNJ are kept — Bengali/Persian conjuncts need them.
    text = re.sub(r"[\ufeff\ufffd\u200b\u200e\u200f\u2060\u202a-\u202e\u2066-\u2069]", "", text)
    text = text.replace("\u00a0", " ")
    text = "".join(c for c in text if c in "\n\t" or unicodedata.category(c) != "Cc")
    # Protect URLs/emails from punctuation-spacing fixes below.
    _protected = []
    def _stash(m):
        _protected.append(m.group(0)); return "\ue000%d\ue001" % (len(_protected)-1)
    text = re.sub(r"https?://\S+|www\.\S+|[\w.+-]+@[\w-]+\.[\w.-]+", _stash, text)
    # One canonical form for য়/ড়/ঢ় (precomposed vs য+় etc.) so the
    # same word always matches/renders the same way.
    text = (text.replace("\u09df", "\u09af\u09bc")
                .replace("\u09dc", "\u09a1\u09bc")
                .replace("\u09dd", "\u09a2\u09bc"))
    # Orphan vowel sign / virama with no base letter renders as a
    # broken dotted circle — drop it (start, or after space/punct).
    text = re.sub(r"(^|[\s।.!?,;:()\[\]{}'\"“”‘’—-])[\u0981-\u0983\u09bc\u09be-\u09cc\u09cd\u09d7]+",
                  r"\1", text)
    # Virama before a space/punctuation/end is a broken conjunct.
    text = re.sub(r"\u09cd(?=[\s।.!?,;:()\[\]{}'\"“”‘’—-]|$)", "", text)
    # Common misspellings -> correct Bangla (whole word only).
    for bad, good in BANGLA_FIXES:
        if bad in text:
            text = re.sub(r"(?<![\u0980-\u09ff])" + re.escape(bad) +
                          r"(?![\u0980-\u09ff])", good, text)
    # Phrase-level fixes (কী vs কি, joined words, spacing).
    for bad, good in (("কি ভাবে", "কীভাবে"), ("কি করে", "কী করে"),
                      ("কি নাম", "কী নাম"), ("যে কোনো", "যেকোনো"),
                      ("যে কোন", "যেকোনো"), ("সে জন্য", "সেজন্য"),
                      ("এ জন্য", "এজন্য"), ("এই টা", "এটা"), ("ওই টা", "ওটা"),
                      ("থেকে পরে গেল", "থেকে পড়ে গেল"), ("বিপদে পরলে", "বিপদে পড়লে"),
                      ("মা কে ডাক", "মাকে ডাক"), ("বাবা কে ডাক", "বাবাকে ডাক"),
                      ("কি চাও", "কী চাও"), ("কি হবে", "কী হবে"),
                      ("কি করব", "কী করব"), ("কি জানো", "কী জানো"),
                      ("সব গুলো", "সবগুলো"), ("অনেক গুলো", "অনেকগুলো"),
                      ("কিছু টা", "কিছুটা"), ("এক টু", "একটু")):
        text = text.replace(bad, good)
    # "লেখা গুলো" -> "লেখাগুলো" (plural suffix joins its noun).
    text = re.sub(r"([\u0980-\u09ff]) (গুলো|গুলি|গুলা)(?![\u0980-\u09ff])",
                  r"\1\2", text)
    # Punctuation spacing: no space before ।?!,, one space after ।?!
    # (never inside decimals 3.50 / thousands 1,000 / times 12:30).
    text = re.sub(r"[ \t]+([।?!,;:])", r"\1", text)
    text = re.sub(r"(\d)\s+([.,:])\s*(\d)", r"\1\2\3", text)
    text = re.sub(r"([।?!])(?=[^\s\d।?!,;:])", r"\1 ", text)
    text = re.sub(r"([,;:])(?=[^\s\d,;:])", r"\1 ", text)
    text = re.sub(r"।।+", "।", text)
    text = re.sub(r",,+", ",", text)
    text = re.sub(r"([?!])\1{2,}", r"\1\1", text)
    text = re.sub(r"\.\.\.\.+", "...", text)
    for i, u in enumerate(_protected):
        text = text.replace("\ue000%d\ue001" % i, u.rstrip("।,;:!?") if False else u)
    return text

def safe_truncate(text, limit):
    """Truncate without splitting a Bengali grapheme: never cut just
    before a combining mark, vowel sign, virama (্) or ZWJ/ZWNJ."""
    text = fix_text(text)
    if len(text) <= limit: return text
    cut = limit
    while cut > 0 and cut < len(text) and (
            unicodedata.combining(text[cut])
            or unicodedata.category(text[cut]) in ("Mn", "Mc", "Me")
            or text[cut] in "\u09cd\u200c\u200d\ufe0f"
            or text[cut-1] in "\u09cd\u200c\u200d"
            or "\U0001f3fb" <= text[cut] <= "\U0001f3ff"      # skin tone
            or "\U0001f1e6" <= text[cut-1] <= "\U0001f1ff"):  # flag pair
        cut -= 1
    if cut == 0 and text:
        # First grapheme cluster alone exceeds limit (family emoji):
        # return it whole rather than an empty/broken string.
        cut = 1
        while cut < len(text) and (unicodedata.combining(text[cut])
                or text[cut] in "\u200c\u200d\ufe0f"
                or text[cut-1] in "\u200c\u200d"
                or "\U0001f3fb" <= text[cut] <= "\U0001f3ff"):
            cut += 1
        return text[:cut]
    # prefer a word boundary when one is nearby
    sp = text.rfind(" ", max(0, cut-60), cut)
    if sp > cut - 60 and sp > 0: cut = sp
    return text[:cut].rstrip()

def decode_utf8(data):
    """Decode provider bytes as UTF-8; never silently drop bytes
    (ignore-mode could eat half a Bengali character)."""
    try:
        return fix_text(data.decode("utf-8"))
    except UnicodeDecodeError:
        return fix_text(data.decode("utf-8", "replace"))

def surrogate():
    tok = os.environ.get("TELEGRAM_BOT_TOKEN")
    if tok: return tok
    if dynamic_credential_entry is None:
        raise RuntimeError("TELEGRAM_BOT_TOKEN env var is not set")
    return dynamic_credential_entry("custom.telegram-bot")["surrogate"]

def api(method, params=None, files=None, timeout=90):
    url = f"https://api.telegram.org/bot{surrogate()}/{method}"
    if files:
        boundary = uuid.uuid4().hex; body = b""
        for k, v in (params or {}).items():
            body += f"--{boundary}\r\nContent-Disposition: form-data; name=\"{k}\"\r\n\r\n{v}\r\n".encode("utf-8")
        for k, (fn, data, ct) in files.items():
            body += f"--{boundary}\r\nContent-Disposition: form-data; name=\"{k}\"; filename=\"{fn}\"\r\nContent-Type: {ct}\r\n\r\n".encode("utf-8") + data + b"\r\n"
        body += f"--{boundary}--\r\n".encode("utf-8")
        req = urllib.request.Request(url, data=body, headers={"Content-Type": f"multipart/form-data; boundary={boundary}"})
    else:
        req = urllib.request.Request(url, data=urllib.parse.urlencode(params or {}).encode("utf-8"))
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read())

MENU = {"inline_keyboard": [
 [{"text": "💬 AI চ্যাট ✨ •🎟️১", "callback_data": "chat"}, {"text": "🍌 Nano Banana ছবি •🎟️১০", "callback_data": "image"}],
 [{"text": "🎬 Flow Video •🎟️১০-৯০", "callback_data": "flowvideo"}, {"text": "🚀 Grok ভিডিও •🎟️১০-৯০", "callback_data": "grokvideo"}],
 [{"text": "🎞 Vids ভিডিও •🎟️১২ • দিনে ২০", "callback_data": "vids"}, {"text": "✂️ ভিডিও ক্লিপ •🎟️৮", "callback_data": "clip"}],
 [{"text": "🎨 2D কার্টুন •🎟️২০", "callback_data": "cartoon"}, {"text": "🧩 Skills • ফ্রি/🎟️৪", "callback_data": "skills"}],
 [{"text": "🎟️ Credits / দাম", "callback_data": "flowcredits"}, {"text": "🎞 স্লাইডশো •🎟️৮", "callback_data": "frames"}],
 [{"text": "📖 গল্প •🎟️৬", "callback_data": "story"}, {"text": "🔊 ভয়েস •🎟️৫", "callback_data": "voice"}],
 [{"text": "🌐 অনুবাদ •🎟️২", "callback_data": "translate"}, {"text": "🎵 গান •🎟️১৫", "callback_data": "music"}],
 [{"text": "💎 Assets • ফ্রি", "callback_data": "assets"}, {"text": "✅ Task • ফ্রি", "callback_data": "tasks"}],
 [{"text": "✍️ ক্যাপশন •🎟️৩", "callback_data": "caption"}, {"text": "🎬 স্ক্রিপ্ট •🎟️৬", "callback_data": "script"}],
 [{"text": "📚 পড়াশোনা •🎟️৪", "callback_data": "study"}, {"text": "❓ কুইজ •🎟️৩", "callback_data": "quiz"}, {"text": "✨ Prompt •🎟️৪", "callback_data": "prompt"}],
 [{"text": "🔑 Keyword •🎟️৩", "callback_data": "keyword"}, {"text": "💻 Code •🎟️৮", "callback_data": "code"}, {"text": "#️⃣ হ্যাশট্যাগ •🎟️১", "callback_data": "hashtag"}],
 [{"text": "🔎 Deep Search •🎟️৮", "callback_data": "deepsearch"}, {"text": "👤 নাম সার্চ •🎟️২", "callback_data": "socialsearch"}],
 [{"text": "🌦 আবহাওয়া •🎟️১", "callback_data": "weather"}, {"text": "🕌 নামাজ •🎟️১", "callback_data": "prayer"}],
 [{"text": "⏰ রিমাইন্ডার •🎟️১", "callback_data": "remind"}, {"text": "🧮 ক্যালকুলেটর •🎟️১", "callback_data": "calc"}],
 [{"text": "🔳 QR কোড •🎟️১", "callback_data": "qr"}, {"text": "📧 Temp Mail •🎟️২", "callback_data": "tempmail"}],
 [{"text": "📥 Inbox • ফ্রি", "callback_data": "inbox"}, {"text": "👥 রেফার • ফ্রি", "callback_data": "ref"}],
 [{"text": "🎟️ প্রোমো কোড • ফ্রি", "callback_data": "promo"}, {"text": "🪙 পয়েন্ট • ফ্রি", "callback_data": "points"}],
 [{"text": "🪪 NID গাইড • ফ্রি", "callback_data": "nidguide"}, {"text": "❤️ ফলো করো • ফ্রি", "callback_data": "follow"}],
 [{"text": "🛡️ Privacy Policy • ফ্রি", "callback_data": "privacy"}, {"text": "❓ সাহায্য • ফ্রি", "callback_data": "help"}]]}

YOUTUBE_URL="https://www.youtube.com/@islamicvoicebangla03-yt"
FACEBOOK_URL="https://www.facebook.com/61596804174974"
TIKTOK_URL="https://www.tiktok.com/@froutvlog123"
TELEGRAM_URL="https://t.me/mahadiai001"
# Mahadi (29 Dec 2026): entry is ONLY this start screen — channel
# links above, one Start button below. No login page, no follow
# block: pressing Start enters the bot directly.
START_KEYBOARD={"inline_keyboard":[
 [{"text":"▶️ YouTube","url":YOUTUBE_URL},{"text":"👍 Facebook","url":FACEBOOK_URL}],
 [{"text":"🎵 TikTok","url":TIKTOK_URL},{"text":"📢 Telegram চ্যানেল","url":TELEGRAM_URL}],
 [{"text":"✨▶️ Start / শুরু করো ▶️✨","callback_data":"start_enter"}]]}
FOLLOW_KEYBOARD=START_KEYBOARD
DIVIDER="━━━━━━━━━━━━━━━━━━━━"
START_TEXT=(
 "✨🤖✨ <b>Mahadi Ai</b> ✨🤖✨\n"
 +DIVIDER+"\n"
 "আসসালামু আলাইকুম! 👋 আমি <b>Mahadi Ai</b> — তোমার অত্যাধুনিক AI এজেন্ট।\n\n"
 "🌟 <b>যা যা করতে পারি</b> 🌟\n"
 "💬 বাংলাসহ সব ভাষায় AI চ্যাট\n"
 "🍌 Nano Banana দিয়ে সুন্দর ছবি (দিনে ৭টা)\n"
 "🎬 Flow Video + 🎞 Vids ভিডিও\n"
 "🔊 ভয়েস • 📖 গল্প • 🎬 স্ক্রিপ্ট • 📚 পড়াশোনা\n"
 +DIVIDER+"\n"
 "📢 আমাদের Telegram চ্যানেলে জয়েন করো — চ্যানেলের ভিতরে একটা কোড দেওয়া আছে। সেই কোডটা বটের প্রোমো কোড সেকশনে পেস্ট করলেই ৫,০০০ কয়েন ফ্রি পাবে!\n"
 "🎟️ প্রোমো কোড বটের ভিতরেও দেওয়া আছে: <code>MAHADI5000</code>\n"
 "📌 বিশেষ দ্রষ্টব্য: এগুলো শুধু বটের ভিতরের মজার টোকেন — টাকা বা ক্রিপ্টো নয়, তোলা যাবে না।\n"
 +DIVIDER+"\n"
 "❤️ উপরে আমাদের চ্যানেল/পেজের লিংক রইল।\n"
 "👇 <b>নিচের Start বাটনে চাপ দিলেই সরাসরি বটে ঢুকবে</b> — লগইন লাগবে না!")
FOLLOW_TEXT=START_TEXT
def send_start_screen(chat, prefix=""):
    return send_text(chat, prefix+START_TEXT, reply_markup=START_KEYBOARD, parse_mode="HTML")
def send_follow(chat):
    return send_start_screen(chat)
def handle_start_enter(chat, prefix=""):
    # Direct entry (Mahadi 29 Dec 2026): no login, no follow block,
    # and NO automatic bonus on Start. The 5,000 coins come only from
    # pasting the channel code in the promo code section.
    confirmed_users.add(chat); save_confirmed()
    bal=feature_balance(chat)
    bonus=f"🪙 <b>তোমার টোকেন ব্যালেন্স: {_bn_num(bal)}</b> ✨\n"
    send_text(chat, prefix+
              "✨🤖✨ <b>স্বাগতম Mahadi Ai-তে!</b> ✨🤖✨\n"+DIVIDER+"\n"
              "আসসালামু আলাইকুম! 👋 আমি <b>Mahadi Ai</b>, তোমার অত্যাধুনিক AI এজেন্ট।\n"
              "💬 কথা বলো, প্রশ্ন করো — সাথে সাথে উত্তর দেবো।\n"
              "🍌 ছবি • 🎬 ভিডিও • 🔊 ভয়েস • 📖 গল্প — সবই বানাতে পারি।\n"
              +DIVIDER+"\n"+bonus+
              "👥 বন্ধুদের ডাকতে তোমার রেফারেল লিংক পেতে /ref দাও।\n"
              "👇 নিচে ফিচার বেছে নাও, তারপর শুধু প্রম্পট লেখো!", menu=True, parse_mode="HTML")
    send_open_app(chat)

CONFIRMED_FILE=os.path.join(DATA_DIR,"confirmed_users.json")
def load_confirmed():
    try: return set(json.load(open(CONFIRMED_FILE)))
    except Exception: return set()
confirmed_users=load_confirmed()
def save_confirmed():
    json.dump(sorted(confirmed_users),open(CONFIRMED_FILE,"w"))
USERS_FILE=os.path.join(DATA_DIR,"users.json"); STATS_FILE=os.path.join(DATA_DIR,"stats.json"); ADMINS_FILE=os.path.join(DATA_DIR,"admin_ids.json")
def _loadj(f,d):
    try: return json.load(open(f))
    except Exception: return d
def record_user(msg):
    try:
        u=msg.get("from") or {}; uid=str(u.get("id") or msg["chat"]["id"])
        users=_loadj(USERS_FILE,{}); rec=users.get(uid,{})
        rec.update({k:u.get(k) for k in ("first_name","last_name","username") if u.get(k)})
        rec["last_seen"]=datetime.datetime.now().strftime("%Y-%m-%d %H:%M"); rec["messages"]=rec.get("messages",0)+1
        users[uid]=rec; json.dump(users,open(USERS_FILE,"w"),ensure_ascii=False)
        st=_loadj(STATS_FILE,{}); st["messages"]=st.get("messages",0)+1; json.dump(st,open(STATS_FILE,"w"))
    except Exception: pass
def is_admin(chat):
    env_ids = [int(x) for x in re.findall(r"\d+", os.environ.get("ADMIN_IDS", ""))]
    return chat in env_ids or chat in _loadj(ADMINS_FILE,[])

# ---------- Admin-editable settings (Mahadi can change later himself) ----------
SETTINGS_FILE=os.path.join(DATA_DIR,"settings.json")
FEATURES={"ai_chat":"💬 AI চ্যাট","image":"🖼 ছবি","video":"🎬 Flow Video","voice":"🔊 ভয়েস","clone":"🎙 ভয়েস ক্লোন","poster":"🖼 পোস্টার/ফন্ট","tempmail":"📧 Temp Mail","ref":"👥 রেফারেল","follow_gate":"❤️ ফলো গেট","music":"🎵 গান/মিউজিক","cartoon":"🎨 2D কার্টুন (voice+skill)","vids":"🎞 Vids সিন ভিডিও (দিনে ২০)","skills":"🧩 Skills তালিকা","assets":"💎 Assets/NFT","tools":"🧮 টুলস (weather/prayer/calc/qr/remind)","nidguide":"🪪 NID গাইড (অফিসিয়াল)"}
DEFAULT_SETTINGS={"features":{k:True for k in FEATURES},"custom_commands":[],"welcome_text":"","help_extra":"","maintenance":False,"maintenance_text":"🛠 বট এখন আপডেট হচ্ছে, একটু পরে আবার এসো।","banned_users":[],"announcement":""}
def load_settings():
    d=_loadj(SETTINGS_FILE,{})
    if not isinstance(d,dict): d={}
    out=dict(DEFAULT_SETTINGS); out.update(d)
    f=dict(DEFAULT_SETTINGS["features"]); f.update(d.get("features") or {}); out["features"]=f
    return out
def save_settings(d):
    tmp=SETTINGS_FILE+".tmp"; json.dump(d,open(tmp,"w"),ensure_ascii=False,indent=1); os.replace(tmp,SETTINGS_FILE)
def feature_on(name): return bool(load_settings()["features"].get(name,True))
def custom_command(text):
    m=re.match(r"/([a-z0-9_]{2,32})(?:@\w+)?(?:\s+(.*))?$",text.strip(),re.I|re.S)
    if not m: return None
    name=m.group(1).lower(); arg=(m.group(2) or "").strip()
    for c in load_settings().get("custom_commands",[]):
        if c.get("enabled",True) and str(c.get("name","")).lower()==name:
            return str(c.get("response","")).replace("{arg}",arg).replace("{command}","/"+name)
    return None
def admin_keyboard():
    return {"inline_keyboard":[
      [{"text":"📊 Stats","callback_data":"adm:stats"},{"text":"👥 Users","callback_data":"adm:users"}],
      [{"text":"⚙️ Feature On/Off","callback_data":"adm:features"},{"text":"🧩 আমার কমান্ড","callback_data":"adm:cmds"}],
      [{"text":"📢 Broadcast","callback_data":"adm:broadcast"},{"text":"🔧 Settings","callback_data":"adm:settings"}]]}
def features_text():
    st=load_settings(); lines=["⚙️ Feature On/Off — বদলাতে লেখো: /toggle image"]
    for k,label in FEATURES.items(): lines.append(f"{'✅' if st['features'].get(k,True) else '❌'} {label} — /toggle {k}")
    return "\n".join(lines)
def cmds_text():
    cmds=load_settings().get("custom_commands",[])
    if not cmds: return "🧩 এখনো নিজের কমান্ড নেই।\nযোগ করো:\n/addcmd salam | ওয়ালাইকুম আসসালাম!\nতারপর যে কেউ /salam দিলেই ওই উত্তর পাবে।"
    lines=["🧩 তোমার নিজের কমান্ড:"]
    for c in cmds: lines.append(f"{'✅' if c.get('enabled',True) else '❌'} /{c.get('name')} — {str(c.get('response',''))[:80]}")
    lines.append("\nযোগ: /addcmd নাম | উত্তর\nমোছো: /delcmd নাম\nচালু/বন্ধ: /cmdtoggle নাম")
    return "\n".join(lines)
def settings_text():
    st=load_settings()
    return ("🔧 Settings\n"
      f"🛠 Maintenance: {'ON' if st.get('maintenance') else 'OFF'}  (/maintenance on|off)\n"
      f"👋 Welcome লেখা: {st.get('welcome_text') or '(ডিফল্ট)'}  (/setwelcome লেখা)\n"
      f"❓ Help-এ বাড়তি লেখা: {st.get('help_extra') or '(নেই)'}  (/sethelp লেখা)\n"
      f"🚫 Banned: {st.get('banned_users') or 'কেউ না'}  (/ban ID, /unban ID)\n"
      "⚙️ /features — feature on/off\n🧩 /cmds — নিজের কমান্ড\n📢 /broadcast মেসেজ")

# ---------- Referral system ----------
# Mahadi (28 Dec 2026): signing up with a valid refer code gives the
# NEW user 1,000 free fun tokens, once only. Fun tokens/points inside
# the bot/app only - never money or crypto, cannot be withdrawn.
REFER_BONUS_TOKENS = 1000
REFER_BONUS_NOTE = ("📌 বিশেষ দ্রষ্টব্য: সাইন আপের সময় বন্ধুর সঠিক রেফার কোড দিলে "
                    "তুমি একবার ১,০০০ টোকেন ফ্রি পাবে। 🪙 এগুলো শুধু বট/অ্যাপের "
                    "ভিতরের মজার টোকেন/পয়েন্ট — টাকা বা ক্রিপ্টো নয়, তোলা যাবে না।")
REFERRALS_FILE=os.path.join(DATA_DIR,"referrals.json")
_ref_lock=threading.Lock()
def _load_refs():
    d=_loadj(REFERRALS_FILE,{})
    if not isinstance(d,dict): d={}
    d.setdefault("referred_by",{}); d.setdefault("referrals",{})
    return d
def _save_refs(d):
    tmp=REFERRALS_FILE+".tmp"
    json.dump(d,open(tmp,"w"),ensure_ascii=False); os.replace(tmp,REFERRALS_FILE)
def ref_link(chat): return f"https://t.me/mahadiai_bot?start=ref_{chat}"
def ref_count(chat):
    return len(_load_refs()["referrals"].get(str(chat),[]))
def record_referral(new_user, referrer_id):
    """Count a referral once, only for a genuinely new user. Returns True if recorded."""
    try: referrer_id=int(referrer_id)
    except Exception: return False
    if referrer_id==new_user or referrer_id<=0: return False
    with _ref_lock:
        d=_load_refs()
        if str(new_user) in d["referred_by"]: return False
        d["referred_by"][str(new_user)]=referrer_id
        lst=d["referrals"].setdefault(str(referrer_id),[])
        if new_user not in lst: lst.append(new_user)
        _save_refs(d)
    return True
def send_ref(chat):
    link=ref_link(chat); count=ref_count(chat)
    users=_loadj(USERS_FILE,{})
    names=[]
    for uid in _load_refs()["referrals"].get(str(chat),[])[-10:]:
        rec=users.get(str(uid),{})
        nm=" ".join(x for x in [rec.get("first_name"),rec.get("last_name")] if x) or (("@"+rec["username"]) if rec.get("username") else str(uid))
        names.append("• "+html.escape(nm))
    text=("👥 <b>তোমার রেফারেল লিংক ও রেফার কোড</b>\n\n"
          f"<code>{link}</code>\n👆 লিংকে ট্যাপ করলেই কপি হবে।\n"
          f"🎟️ তোমার রেফার কোড: <code>ref_{chat}</code> — বন্ধু সাইন আপ "
          "ফর্মে এই কোড বসালেও তোমার রেফারেল গোনা হবে।\n\n"
          f"🎉 তোমার লিংক দিয়ে যোগ দিয়েছে: <b>{count} জন</b>\n\n"
          + REFER_BONUS_NOTE)
    if names: text+="\n\nসর্বশেষ যারা এসেছে:\n"+"\n".join(names)
    text+="\n\nবন্ধুদের এই লিংক পাঠাও — তারা বটে ঢুকলেই তোমার রেফারেল সংখ্যা বাড়বে! 🚀"
    share="https://t.me/share/url?"+urllib.parse.urlencode(
        {"url":link,"text":"🤖 Mahadi Ai বট ব্যবহার করো — AI চ্যাট, ছবি, ভিডিও, ভয়েস আরও অনেক কিছু!"})
    kb={"inline_keyboard":[
        [{"text":"📋 Copy Link","copy_text":{"text":link}}],
        [{"text":"📤 বন্ধুদের পাঠাও","url":share}],
        [{"text":"🔄 Refresh","callback_data":"ref"}]]}
    return send_text(chat,text,reply_markup=kb,parse_mode="HTML")

# ---------- Promo code + fun points (not money/crypto) ----------
POINTS_FILE=os.path.join(DATA_DIR,"points.json")
# sha256(normalised code) -> {amount, expires (Dhaka date, inclusive),
# limit (max users)}. Redeem checks stay HASHED. Mahadi (29 Dec 2026,
# reversing the 28 Dec channel-only rule): the posted promo code is
# also shown inside the bot/app promo section (no copy button, Mahadi 29 Dec 2026).
# Channel promo = 5,000 free fun coins (Mahadi 29 Dec 2026), valid until 28 Jan 2027,
# first 100 users only (Mahadi, 28 Dec 2026).
PROMO_CODE_HASHES={"bb39abf019126dc0c1cb1c166126bd123c8fce0bb9cea33a41e12c36bf9470fa": {"amount": 5000},
             "5c064d88656a9a32190a655645bbf66312eb8cc42886f9a19a425f8cb7bb1efd": {"amount": 5000, "expires": "2027-01-28", "limit": 100}}
PROMO_POSTED_CODE="MAHADI5000"
PROMO_CHANNEL_TEXT=(
 "🎁✨ <b>প্রোমো কোড</b> ✨🎁\n"+DIVIDER+"\n"
 "🎟️ প্রোমো কোড: <code>MAHADI5000</code> — কোডটা কপি করে এখানেই পেস্ট করে পাঠাও, <b>৫,০০০ কয়েন ফ্রি</b> পাবে (একবারই)!\n"
 "📢 আমাদের Telegram চ্যানেলেও একটা কোড দেওয়া আছে — চ্যানেল জয়েন করে সেই কোডটাও এখানে বসাতে পারো: "+TELEGRAM_URL+"\n"
 +DIVIDER+"\n"
 "📌 বিশেষ দ্রষ্টব্য: এগুলো শুধু বটের মজার টোকেন — টাকা বা ক্রিপ্টো নয়, তোলা যাবে না।")
PROMO_CHANNEL_KEYBOARD={"inline_keyboard":[
 [{"text":"📢 Telegram চ্যানেলে যাও","url":TELEGRAM_URL}],
 [{"text":"💬 AI চ্যাট","callback_data":"chat"},
  {"text":"🌐 সব ফিচার","callback_data":"menu"},
  {"text":"❌ বাতিল","callback_data":"act:cancel"}]]}
_points_lock=threading.Lock()
def _norm_promo(code):
    code=(code or "").strip().upper().translate(str.maketrans("০১২৩৪৫৬৭৮৯","0123456789"))
    return re.sub(r"[\s\-_]+","",code)
def _load_points():
    d=_loadj(POINTS_FILE,{})
    return d if isinstance(d,dict) else {}
def points_balance(chat):
    rec=_load_points().get(str(chat)) or {}
    return int(rec.get("points",0) or 0)
def award_fun_tokens(chat, amount, bonus_key):
    """Add fun tokens once per bonus_key. Returns (awarded, balance)."""
    try: chat=int(chat); amount=int(amount)
    except Exception: return (0, 0)
    if chat<=0 or amount<=0 or not bonus_key:
        return (0, points_balance(chat))
    with _points_lock:
        d=_load_points(); rec=d.get(str(chat)) or {"points":0,"promo_redeemed":[]}
        bonuses=rec.setdefault("bonuses",[])
        if bonus_key in bonuses:
            return (0, int(rec.get("points",0) or 0))
        bonuses.append(bonus_key)
        rec["points"]=int(rec.get("points",0) or 0)+amount
        rec["last_bonus_at"]=datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
        d[str(chat)]=rec
        tmp=POINTS_FILE+".tmp"; json.dump(d,open(tmp,"w"),ensure_ascii=False); os.replace(tmp,POINTS_FILE)
    _credit_feature_tokens(chat, amount)  # tokens are spendable in features
    return (amount, rec["points"])
def award_refer_bonus(chat):
    return award_fun_tokens(chat, REFER_BONUS_TOKENS, "refer_signup_1000")
def _promo_today():
    return (datetime.datetime.now(datetime.timezone.utc)
            + datetime.timedelta(hours=6)).strftime("%Y-%m-%d")
def redeem_promo(chat, code):
    """Returns (status, amount, balance):
    ok / already / invalid / expired / limit."""
    code=_norm_promo(code)
    code_hash=hashlib.sha256(code.encode()).hexdigest()
    if code_hash not in PROMO_CODE_HASHES: return ("invalid",0,points_balance(chat))
    info=PROMO_CODE_HASHES[code_hash]
    if isinstance(info,(int,float)): info={"amount":int(info)}
    if info.get("expires") and _promo_today()>info["expires"]:
        return ("expired",0,points_balance(chat))
    with _points_lock:
        d=_load_points(); rec=d.get(str(chat)) or {"points":0,"promo_redeemed":[]}
        # old local records stored the plain code; new ones store its hash
        if code in rec.get("promo_redeemed",[]) or code_hash in rec.get("promo_redeemed",[]):
            return ("already",0,int(rec.get("points",0) or 0))
        if info.get("limit"):
            used=sum(1 for r in d.values()
                     if isinstance(r,dict) and (code in (r.get("promo_redeemed") or [])
                                                or code_hash in (r.get("promo_redeemed") or [])))
            if used>=int(info["limit"]):
                return ("limit",0,int(rec.get("points",0) or 0))
        amt=int(info["amount"])
        rec["points"]=int(rec.get("points",0) or 0)+amt
        rec.setdefault("promo_redeemed",[]).append(code_hash)
        rec["last_promo_at"]=datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
        d[str(chat)]=rec
        tmp=POINTS_FILE+".tmp"; json.dump(d,open(tmp,"w"),ensure_ascii=False); os.replace(tmp,POINTS_FILE)
    _credit_feature_tokens(chat, amt)  # promo tokens deduct in features
    return ("ok",amt,feature_balance(chat))
def send_points(chat):
    bal=feature_balance(chat)
    send_text(chat, f"🪙✨ <b>তোমার টোকেন/ক্রেডিট ব্যালেন্স: {_bn_num(bal)}</b> ✨🪙\n"+DIVIDER+f"\n🧩 এই টোকেন দিয়েই ফিচার চলবে — 🍌 ছবি ১০, 🎨 কার্টুন ২০, 💬 চ্যাট ১ টোকেন করে কাটবে।\n🎁 প্রতিদিন /claim দিলে ফ্রি ক্রেডিট পাবে।\n⭐ এটা শুধু বটের মজার টোকেন — টাকা বা ক্রিপ্টো নয়, তোলা যাবে না।\n"+DIVIDER+"\n🎟️ প্রোমো কোড বটের ভিতরেও দেওয়া আছে: <code>MAHADI5000</code> — প্রোমো কোড সেকশনে বসালেই ৫,০০০ কয়েন ফ্রি (একবারই)। চ্যানেলেও কোড আছে: "+TELEGRAM_URL,
              reply_markup={"inline_keyboard":[[{"text":"🎟️ প্রোমো কোড এখানে বসাও","callback_data":"promo"}],[{"text":"📢 Telegram চ্যানেলে যাও","url":TELEGRAM_URL}],
                                                [{"text":"💬 AI চ্যাট","callback_data":"chat"},{"text":"🌐 সব ফিচার","callback_data":"menu"}]]}, parse_mode="HTML")
def send_promo_result(chat, code):
    status,amt,bal=redeem_promo(chat,code)
    if status=="ok":
        send_text(chat, f"🎉 অভিনন্দন! প্রোমো কোড সঠিক হয়েছে!\n🪙 +{amt} কয়েন ফ্রি পেয়েছো।\n💰 এখন তোমার ব্যালেন্স: {bal} পয়েন্ট\n\n⭐ এটা শুধু বটের মজার পয়েন্ট/টোকেন — টাকা বা ক্রিপ্টো নয়, তোলা যাবে না।",
                  reply_markup={"inline_keyboard":[[{"text":"🪙 আমার পয়েন্ট","callback_data":"points"}],
                                                    [{"text":"💬 AI চ্যাট","callback_data":"chat"},{"text":"🌐 সব ফিচার","callback_data":"menu"}]]})
    elif status=="already":
        send_text(chat, f"⚠️ এই প্রোমো কোডটা তুমি আগেই ব্যবহার করেছো — প্রোমো কোড একবারই পাওয়া যায়।\n🪙 তোমার ব্যালেন্স: {bal} পয়েন্ট")
    elif status=="expired":
        send_text(chat, "⌛ এই প্রোমো কোডের মেয়াদ শেষ হয়ে গেছে।\n📢 নতুন কোডের জন্য আমাদের Telegram চ্যানেল ফলো করো: https://t.me/mahadiai001")
    elif status=="limit":
        send_text(chat, "😔 দুঃখিত! এই প্রোমো কোডের সীমা (প্রথম ১০০ জন) শেষ হয়ে গেছে।\n📢 নতুন কোডের জন্য আমাদের Telegram চ্যানেল ফলো করো: https://t.me/mahadiai001")
    else:
        send_text(chat, "❌ এই প্রোমো কোডটা ঠিক নয়।\n🎟️ বটের প্রোমো কোড: MAHADI5000 — ঠিকমতো কপি করে এখানে বসাও। চ্যানেলেও কোড আছে: "+TELEGRAM_URL, reply_markup=PROMO_CHANNEL_KEYBOARD)
    return status

# ---------- Flow Video credits (50 free, not money/crypto) ----------
# Mahadi (28 Dec 2026): Google-Flow-like video with a 50-credit system.
# Like Google Flow: 50 credits a day. Cost per second: 360p=1, 720p=3
# (so a 10s 720p video = 30 credits, a 10s 360p video = 10 credits).
# Every user starts with 50; +50 can be claimed once per Dhaka day.
# Credits are bot-internal only: not money, not crypto, cannot withdraw.
# A failed generation (Gemini quota / render error) is refunded in full.
FLOW_WELCOME_CREDITS = 50
FLOW_COST_PER_SEC = {"360p": 1, "720p": 3, "1080p": 6}
FLOW_VIDEO_COST = 30  # default: 10s at 720p
FLOW_DAILY_CREDITS = 50
FLOW_CREDITS_FILE = os.path.join(DATA_DIR, "flow_credits.json")
_flow_lock = threading.Lock()
def _flow_today():
    return (datetime.datetime.now(datetime.timezone.utc)
            + datetime.timedelta(hours=6)).strftime("%Y-%m-%d")
def _load_flow():
    d = _loadj(FLOW_CREDITS_FILE, {})
    return d if isinstance(d, dict) else {}
def _save_flow(d):
    tmp = FLOW_CREDITS_FILE + ".tmp"
    json.dump(d, open(tmp, "w"), ensure_ascii=False); os.replace(tmp, FLOW_CREDITS_FILE)
def _flow_rec(d, chat):
    rec = d.get(str(chat))
    if not isinstance(rec, dict):
        rec = {"credits": FLOW_WELCOME_CREDITS, "welcome_granted": True,
               "videos": 0, "total_spent": 0, "last_claim": ""}
        d[str(chat)] = rec
    return rec
def flow_balance(chat):
    with _flow_lock:
        d = _load_flow(); rec = _flow_rec(d, chat); _save_flow(d)
        return int(rec.get("credits", 0) or 0)
def flow_spend(chat, cost=FLOW_VIDEO_COST):
    """Atomically deduct. Returns (ok, balance_after_or_current)."""
    with _flow_lock:
        d = _load_flow(); rec = _flow_rec(d, chat)
        bal = int(rec.get("credits", 0) or 0)
        if bal < cost:
            _save_flow(d); return (False, bal)
        rec["credits"] = bal - cost
        rec["videos"] = int(rec.get("videos", 0) or 0) + 1
        rec["total_spent"] = int(rec.get("total_spent", 0) or 0) + cost
        _save_flow(d); return (True, rec["credits"])
def flow_refund(chat, cost=FLOW_VIDEO_COST):
    with _flow_lock:
        d = _load_flow(); rec = _flow_rec(d, chat)
        rec["credits"] = int(rec.get("credits", 0) or 0) + cost
        rec["videos"] = max(0, int(rec.get("videos", 0) or 0) - 1)
        rec["total_spent"] = max(0, int(rec.get("total_spent", 0) or 0) - cost)
        _save_flow(d); return rec["credits"]
def flow_claim_daily(chat):
    """Returns (claimed_bool, balance). +50 once per Dhaka day."""
    with _flow_lock:
        d = _load_flow(); rec = _flow_rec(d, chat)
        if rec.get("last_claim") == _flow_today():
            _save_flow(d); return (False, int(rec.get("credits", 0) or 0))
        rec["last_claim"] = _flow_today()
        rec["credits"] = int(rec.get("credits", 0) or 0) + FLOW_DAILY_CREDITS
        _save_flow(d); return (True, rec["credits"])
def flow_keyboard():
    return {"inline_keyboard": [
        [{"text": "🎬 Flow Video বানাও", "callback_data": "flowvideo"},
         {"text": "🎁 আজকের ফ্রি ক্রেডিট নাও", "callback_data": "flowclaim"}],
        [{"text": "🎟️ আমার Credits", "callback_data": "flowcredits"},
         {"text": "🌐 সব ফিচার", "callback_data": "menu"}]]}
def send_flow_credits(chat):
    bal = flow_balance(chat); fbal = feature_balance(chat)
    send_text(chat, f"🎟️ তোমার ক্রেডিট ব্যালেন্স\n\n"
              f"🧩 ফিচার ক্রেডিট: {_bn_num(fbal)} (নতুনদের {FEATURE_WELCOME_CREDITS} ফ্রি, প্রতিদিন /claim-এ +{FEATURE_DAILY_CREDITS})\n"
              f"🎬 Flow Video ক্রেডিট: {_bn_num(bal)} (প্রথমে {FLOW_WELCOME_CREDITS} ফ্রি, প্রতিদিন /claim-এ +{FLOW_DAILY_CREDITS})\n"
              "🎬 Flow খরচ: 720p = সেকেন্ডে ৩ ক্রেডিট (10s = ৩০), 360p = সেকেন্ডে ১ (10s = ১০), 1080p = সেকেন্ডে ৬।\n"
              "⚠️ Flow Video বা ছবি/কার্টুন বানাতে ব্যর্থ হলে সেই ক্রেডিট ফেরত পাবে।\n\n"
              + credit_price_text() + "\n\nভিডিও বানাতে লেখো: /flowvideo তোমার বর্ণনা",
              reply_markup=flow_keyboard())
def send_flow_claim(chat):
    ok, bal = flow_claim_daily(chat)
    fok, fbal = feature_claim_daily(chat)
    if ok or fok:
        parts = []
        if fok: parts.append(f"🧩 +{FEATURE_DAILY_CREDITS} ফিচার ক্রেডিট (ব্যালেন্স {fbal})")
        if ok: parts.append(f"🎬 +{FLOW_DAILY_CREDITS} Flow ক্রেডিট (ব্যালেন্স {bal})")
        send_text(chat, "🎉 আজকের ফ্রি ক্রেডিট পেয়েছো!\n" + "\n".join(parts),
                  reply_markup=flow_keyboard())
    else:
        send_text(chat, f"⏳ আজকের ফ্রি ক্রেডিট আগেই নিয়েছো। কাল আবার নিতে পারবে।\n"
                  f"🧩 ফিচার ক্রেডিট: {fbal}  •  🎬 Flow ক্রেডিট: {bal}",
                  reply_markup=flow_keyboard())

# ---------- Feature credits: every feature has a price ----------
# Mahadi (28 Dec 2026): good/powerful features cost more credits,
# weak/simple ones cost less or are free; show the cost everywhere.
# Separate from Flow Video credits (50/day, per-second pricing above)
# and from promo fun-points. New users get 500, +200 claimable daily
# via /claim (which also grants the Flow 50). Admin (Mahadi) is exempt
# so the owner is never blocked. Credits are bot-internal only:
# not money, not crypto, cannot withdraw.
FEATURE_CREDIT_COSTS = {
    "chat": ("💬 AI চ্যাট", 1), "image": ("🖼 ছবি (Nano Banana)", 10),
    "image_edit": ("🖼 ছবি এডিট (মুখ একই)", 10),
    "cartoon": ("🎨 2D কার্টুন ভিডিও", 20), "vids": ("🎞 Vids সিন ভিডিও (দিনে সর্বোচ্চ ২০)", 12), "music": ("🎵 গান বানাও", 15),
    "voice": ("🔊 ভয়েস", 5), "clone_text": ("🎙 ক্লোন ভয়েস", 15),
    "deepsearch": ("🔎 Deep Search", 8), "code": ("💻 Code", 8),
    "story": ("📖 গল্প", 6), "script": ("🎬 ভিডিও স্ক্রিপ্ট", 6),
    "study": ("📚 পড়াশোনা", 4), "quiz": ("❓ কুইজ", 3),
    "caption": ("✍️ ক্যাপশন/টাইটেল", 3), "title": ("🏷 টাইটেল", 2),
    "hashtag": ("#️⃣ হ্যাশট্যাগ", 1), "keyword": ("🔑 Keyword", 3),
    "prompt": ("✨ Prompt Maker", 4), "translate": ("🌐 অনুবাদ", 2),
    "poster": ("🖼 পোস্টার", 3), "clip": ("✂️ ভিডিও এডিট/ক্লিপ", 8),
    "frames": ("🎞 স্লাইডশো", 8), "qr": ("🔳 QR কোড", 1),
    "tempmail": ("📧 Temp Mail", 2), "socialsearch": ("👤 নাম/Username সার্চ", 2),
    "weather": ("🌦 আবহাওয়া", 1), "prayer": ("🕌 নামাজের সময়", 1),
    "remind": ("⏰ রিমাইন্ডার", 1), "calc": ("🧮 ক্যালকুলেটর", 1),
    "skilluse": ("🧩 Skill দিয়ে কাজ", 4), "nft": ("🖼️ Binance NFT প্যাকেজ", 5),
    "inbox": ("📥 Inbox", 0), "skills": ("🧩 Skills তালিকা", 0),
    "assets": ("💎 Assets", 0), "tasks": ("✅ Task options", 0),
    "nidguide": ("🪪 NID গাইড", 0), "ref": ("👥 রেফারেল", 0),
    "promo": ("🎟️ প্রোমো কোড", 0), "points": ("🪙 পয়েন্ট দেখা", 0),
    "follow": ("❤️ ফলো", 0), "help": ("❓ সাহায্য", 0), "menu": ("🌐 মেনু", 0),
}
FEATURE_WELCOME_CREDITS = 500
FEATURE_DAILY_CREDITS = 200
FEATURE_CREDITS_FILE = os.path.join(DATA_DIR, "feature_credits.json")
_feature_lock = threading.Lock()
def _bn_num(n):
    return str(n).translate(str.maketrans("0123456789", "০১২৩৪৫৬৭৮৯"))
def feature_cost(key):
    return FEATURE_CREDIT_COSTS.get(key, ("", 0))[1]
def credit_cost_label(key):
    if key == "flowvideo":
        return "🎟️ Flow Video: সেকেন্ডে ১-৬ ক্রেডিট (সেটিংস অনুযায়ী ১০-৯০)"
    label, cost = FEATURE_CREDIT_COSTS.get(key, ("", 0))
    return f"🎟️ খরচ: {_bn_num(cost)} ক্রেডিট" if cost else "🎟️ খরচ: ফ্রি"
def credit_price_text():
    lines = ["🎟️ ফিচার অনুযায়ী ক্রেডিট খরচ",
             "(ভালো/শক্তিশালী ফিচারে বেশি, সাধারণ ফিচারে কম বা ফ্রি)"]
    for _key, (label, cost) in FEATURE_CREDIT_COSTS.items():
        lines.append(f"{label} — {'ফ্রি' if not cost else _bn_num(cost) + ' ক্রেডিট'}")
    lines.append("🎬 Flow Video — সেকেন্ডে ১-৬ ক্রেডিট (আলাদা Flow ব্যালেন্স, প্রতিদিন ৫০ ফ্রি)")
    lines.append(f"🎁 নতুন ব্যবহারকারী {FEATURE_WELCOME_CREDITS} ফিচার ক্রেডিট ফ্রি পায়; "
                 f"প্রতিদিন /claim-এ +{FEATURE_DAILY_CREDITS} ফিচার ক্রেডিট ও +{FLOW_DAILY_CREDITS} Flow ক্রেডিট।")
    lines.append("⭐ ক্রেডিট শুধু বটের ভিতরের হিসাব — টাকা বা ক্রিপ্টো নয়, তোলা যাবে না।")
    return "\n".join(lines)
def _load_feature_credits():
    d = _loadj(FEATURE_CREDITS_FILE, {})
    return d if isinstance(d, dict) else {}
def _save_feature_credits(d):
    tmp = FEATURE_CREDITS_FILE + ".tmp"
    json.dump(d, open(tmp, "w"), ensure_ascii=False); os.replace(tmp, FEATURE_CREDITS_FILE)
def _feature_rec(d, chat):
    rec = d.get(str(chat))
    if not isinstance(rec, dict):
        rec = {"credits": FEATURE_WELCOME_CREDITS, "welcome_granted": True,
               "total_spent": 0, "last_claim": "", "uses": {}}
        d[str(chat)] = rec
    if not rec.get("points_migrated"):
        # Legacy promo/refer points (before unification) become
        # spendable feature tokens, once only.
        rec["points_migrated"]=True
        try:
            pts=int((_load_points().get(str(chat)) or {}).get("points",0) or 0)
        except Exception:
            pts=0
        if pts>0:
            rec["credits"]=int(rec.get("credits",0) or 0)+pts
    return rec
def _credit_feature_tokens(chat, amount):
    """Promo/refer tokens go into the SAME balance features deduct
    from, so tokens actually work. Sets points_migrated so the
    legacy-points migration below never double-counts them."""
    try: amount=int(amount)
    except Exception: return feature_balance(chat)
    if amount<=0: return feature_balance(chat)
    with _feature_lock:
        d=_load_feature_credits(); rec=d.get(str(chat))
        if not isinstance(rec,dict):
            rec={"credits":FEATURE_WELCOME_CREDITS,"welcome_granted":True,
                 "total_spent":0,"last_claim":"","uses":{}}
            d[str(chat)]=rec
        # Mark migrated BEFORE any _feature_rec migration can run:
        # these tokens are being credited directly, points must not
        # be migrated on top of them.
        if not rec.get("points_migrated"):
            # Old points earned before unification (total minus the
            # amount just added) also become spendable, once.
            legacy=max(0, points_balance(chat)-amount)
            rec["credits"]=int(rec.get("credits",0) or 0)+legacy
        rec["points_migrated"]=True
        rec["credits"]=int(rec.get("credits",0) or 0)+amount
        _save_feature_credits(d); return rec["credits"]
def feature_balance(chat):
    with _feature_lock:
        d = _load_feature_credits(); rec = _feature_rec(d, chat)
        _save_feature_credits(d)
        return int(rec.get("credits", 0) or 0)
def feature_spend(chat, key, cost=None):
    cost = feature_cost(key) if cost is None else int(cost)
    if cost <= 0 or is_admin(chat):
        return (True, feature_balance(chat))
    with _feature_lock:
        d = _load_feature_credits(); rec = _feature_rec(d, chat)
        bal = int(rec.get("credits", 0) or 0)
        if bal < cost:
            _save_feature_credits(d); return (False, bal)
        rec["credits"] = bal - cost
        rec["total_spent"] = int(rec.get("total_spent", 0) or 0) + cost
        uses = rec.setdefault("uses", {}); uses[key] = int(uses.get(key, 0) or 0) + 1
        _save_feature_credits(d); return (True, rec["credits"])
def feature_refund(chat, key, cost=None):
    cost = feature_cost(key) if cost is None else int(cost)
    if cost <= 0 or is_admin(chat):
        return feature_balance(chat)
    with _feature_lock:
        d = _load_feature_credits(); rec = _feature_rec(d, chat)
        rec["credits"] = int(rec.get("credits", 0) or 0) + cost
        rec["total_spent"] = max(0, int(rec.get("total_spent", 0) or 0) - cost)
        _save_feature_credits(d); return rec["credits"]
def feature_claim_daily(chat):
    with _feature_lock:
        d = _load_feature_credits(); rec = _feature_rec(d, chat)
        if rec.get("last_claim") == _flow_today():
            _save_feature_credits(d); return (False, int(rec.get("credits", 0) or 0))
        rec["last_claim"] = _flow_today()
        rec["credits"] = int(rec.get("credits", 0) or 0) + FEATURE_DAILY_CREDITS
        _save_feature_credits(d); return (True, rec["credits"])
def charge_feature(chat, key, cost=None):
    """Deduct the feature's credit cost. True = go ahead.
    Admin exempt; free features always pass; insufficient balance
    explains itself with claim/menu buttons instead of running."""
    cost = feature_cost(key) if cost is None else int(cost)
    if cost <= 0 or is_admin(chat):
        return True
    ok, bal = feature_spend(chat, key, cost)
    if ok:
        return True
    label = FEATURE_CREDIT_COSTS.get(key, (key, cost))[0]
    send_text(chat, f"🎟️ ক্রেডিট কম! {label}-এর জন্য লাগবে {_bn_num(cost)} ক্রেডিট, "
              f"তোমার আছে {_bn_num(bal)} ক্রেডিট।\n"
              f"🎁 প্রতিদিন ফ্রি +{_bn_num(FEATURE_DAILY_CREDITS)} ফিচার ক্রেডিট নাও (/claim), "
              "অথবা কম ক্রেডিটের ফিচার ব্যবহার করো — অনেক ফিচার ফ্রি।",
              reply_markup={"inline_keyboard": [
                  [{"text": "🎁 আজকের ফ্রি ক্রেডিট নাও", "callback_data": "flowclaim"}],
                  [{"text": "🎟️ Credits ও দাম দেখো", "callback_data": "flowcredits"},
                   {"text": "🌐 সব ফিচার", "callback_data": "menu"}]]})
    return False


# ---------- Safe login: email + password + OTP ----------
# SAFETY DESIGN (28 Dec 2026):
# - Password is NEVER asked for or accepted in Telegram chat, and
#   never stored in plain text: PBKDF2-HMAC-SHA256 + random salt.
# - OTP is 6 digits, stored hashed, 10-minute expiry, max 5 tries,
#   delivered only to the linked Telegram account (proves Telegram
#   ownership). Email is the account name; email ownership is NOT
#   verified (no mail server), and the UI says so honestly.
# - Session tokens are random, stored hashed, 7-day expiry.
# - Generic error messages (no account enumeration), no logging of
#   passwords/OTPs/tokens. Accounts file chmod 600.
import hashlib as _hashlib, hmac as _hmac, secrets as _secrets
AUTH_FILE = os.path.join(DATA_DIR, "accounts.json")
_auth_lock = threading.Lock()
pending_login = {}  # chat -> {"stage": email|refer, "email": str, "mode": login|signup}
def _auth_load():
    d = _loadj(AUTH_FILE, {})
    return d if isinstance(d, dict) else {}
def _auth_save(d):
    tmp = AUTH_FILE + ".tmp"
    with open(tmp, "w") as f:
        json.dump(d, f, ensure_ascii=False)
    os.chmod(tmp, 0o600); os.replace(tmp, AUTH_FILE)
    try: os.chmod(AUTH_FILE, 0o600)
    except Exception: pass
def _norm_email(email):
    email = (email or "").strip().lower()
    return email if re.fullmatch(r"[^@\s]{1,64}@[^@\s]{1,255}\.[^@\s]{2,}", email) else ""
def _hash_secret(secret, salt_hex):
    return _hashlib.pbkdf2_hmac("sha256", secret.encode(), bytes.fromhex(salt_hex), 200000).hex()
def _new_otp(rec):
    code = f"{_secrets.randbelow(1000000):06d}"
    salt = _secrets.token_hex(16)
    rec["otp"] = {"salt": salt, "hash": _hash_secret(code, salt),
                  "exp": time.time() + 600, "tries": 0}
    return code
def _norm_refer_code(code):
    code = re.sub(r"\s+", "", str(code or "")).upper().replace("REF-", "REF_")
    return code if re.fullmatch(r"(?:MAI-[A-Z0-9]{6}|REF_\d{3,20}|\d{3,20})", code) else ""
def _ensure_refer(rec, d):
    if not rec.get("refer_code"):
        alphabet = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"
        while True:
            code = "MAI-" + "".join(_secrets.choice(alphabet) for _ in range(6))
            if all(r.get("refer_code") != code for r in d.values()):
                break
        rec["refer_code"] = code
    rec.setdefault("referral_count", 0); rec.setdefault("referred_by", "")
    rec.setdefault("tokens", 0); rec.setdefault("refer_bonus_claimed", False)
    return rec["refer_code"]
def _claim_refer_bonus(rec, telegram_id=None):
    """1000 fun tokens once, when a valid refer code was applied.
    Stored on the account and mirrored to bot points when a Telegram
    account is linked (idempotent in both places)."""
    if not rec.get("referred_by") or rec.get("refer_bonus_claimed"):
        if telegram_id and rec.get("refer_bonus_claimed"):
            award_refer_bonus(telegram_id)
        return 0
    rec["refer_bonus_claimed"] = True
    rec["tokens"] = int(rec.get("tokens", 0) or 0) + REFER_BONUS_TOKENS
    rec["refer_bonus_notice"] = REFER_BONUS_TOKENS
    if telegram_id:
        award_refer_bonus(telegram_id)
    return REFER_BONUS_TOKENS
def _apply_refer(d, email, rec, refer_code, telegram_id=None):
    """(ok, applied, referrer_telegram_id). Optional code; a given
    but unknown MAI- code is ok=False so the form can say so."""
    if not str(refer_code or "").strip():
        return (True, False, None)
    code = _norm_refer_code(refer_code)
    if not code:
        return (False, False, None)
    m = re.fullmatch(r"(?:REF_)?(\d{3,20})", code)
    if m:
        referrer = int(m.group(1))
        if telegram_id and referrer == int(telegram_id):
            return (False, False, None)
        newly = not rec.get("referred_by")
        if newly:
            rec["referred_by"] = "REF_" + m.group(1)
            for other in d.values():
                if other.get("telegram_id") == referrer:
                    _ensure_refer(other, d)
                    other["referral_count"] = int(other.get("referral_count", 0) or 0) + 1
                    break
            _claim_refer_bonus(rec, telegram_id)
        return (True, newly, referrer)
    for other_email, other in d.items():
        if other_email == email:
            continue
        _ensure_refer(other, d)
        if other.get("refer_code") == code:
            newly = not rec.get("referred_by")
            if newly:
                rec["referred_by"] = code
                other["referral_count"] = int(other.get("referral_count", 0) or 0) + 1
                _claim_refer_bonus(rec, telegram_id)
            return (True, newly, other.get("telegram_id"))
    return (False, False, None)
def auth_account_info(email):
    email = _norm_email(email)
    with _auth_lock:
        d = _auth_load(); rec = d.get(email) if email else None
        if not rec:
            return {}
        code = _ensure_refer(rec, d)
        _claim_refer_bonus(rec, rec.get("telegram_id"))
        awarded = int(rec.pop("refer_bonus_notice", 0) or 0)
        _auth_save(d)
        return {"email": email, "refer_code": code,
                "referral_count": int(rec.get("referral_count", 0) or 0),
                "referred_by": rec.get("referred_by", ""),
                "tokens": int(rec.get("tokens", 0) or 0),
                "refer_bonus_tokens": REFER_BONUS_TOKENS,
                "refer_bonus_claimed": bool(rec.get("refer_bonus_claimed")),
                "refer_bonus_awarded": awarded}
def smtp_configured():
    return bool(os.environ.get("SMTP_HOST") and os.environ.get("SMTP_USER")
                and os.environ.get("SMTP_PASS"))
def send_email_otp(email, code):
    """OTP to Gmail/email via SMTP only if configured (env SMTP_HOST/
    SMTP_PORT/SMTP_USER/SMTP_PASS/SMTP_FROM; Gmail = App Password).
    Returns False honestly when SMTP is not set up."""
    if not smtp_configured() or not _norm_email(email):
        return False
    try:
        import smtplib, ssl
        from email.message import EmailMessage
        host = os.environ["SMTP_HOST"]; port = int(os.environ.get("SMTP_PORT", "587") or 587)
        user = os.environ["SMTP_USER"]
        msg = EmailMessage()
        msg["Subject"] = "Mahadi Ai OTP কোড"
        msg["From"] = os.environ.get("SMTP_FROM") or user
        msg["To"] = email
        msg.set_content(f"আসসালামু আলাইকুম!\n\nতোমার Mahadi Ai OTP: {code}\n"
                        "⏳ কোডটা ১০ মিনিট চলবে, কাউকে দেবে না।")
        if os.environ.get("SMTP_SSL") == "1" or port == 465:
            with smtplib.SMTP_SSL(host, port, timeout=15, context=ssl.create_default_context()) as smtp:
                smtp.login(user, os.environ["SMTP_PASS"]); smtp.send_message(msg)
        else:
            with smtplib.SMTP(host, port, timeout=15) as smtp:
                smtp.starttls(context=ssl.create_default_context())
                smtp.login(user, os.environ["SMTP_PASS"]); smtp.send_message(msg)
        return True
    except Exception:
        return False
def auth_register_or_link(email, telegram_id, refer_code=""):
    """Create account (no password yet) or link Telegram to it.
    Returns (ok, otp_code_or_None, message_key). OTP is returned only
    to the caller for delivery to the linked Telegram account."""
    email = _norm_email(email)
    if not email:
        return (False, None, "bad_email")
    try: telegram_id = int(telegram_id)
    except Exception: return (False, None, "bad_telegram")
    with _auth_lock:
        d = _auth_load(); rec = d.get(email)
        if rec and rec.get("telegram_id") and int(rec["telegram_id"]) != telegram_id:
            return (False, None, "linked_other")
        is_new = not rec or not rec.get("pw_hash")
        if not rec:
            rec = {"email": email, "telegram_id": telegram_id,
                   "pw_salt": "", "pw_hash": "", "created": _flow_today(),
                   "sessions": {}}
            d[email] = rec
        rec["telegram_id"] = telegram_id
        _ensure_refer(rec, d)
        referrer_tg = None
        if is_new and str(refer_code or "").strip():
            ok, _applied, referrer_tg = _apply_refer(
                d, email, rec, refer_code, telegram_id)
            if not ok:
                _auth_save(d)
                return (False, None, "bad_refer")
        _claim_refer_bonus(rec, telegram_id)
        code = _new_otp(rec); _auth_save(d)
        if referrer_tg:
            record_referral(telegram_id, referrer_tg)
        return (True, code, "ok")
def auth_request_otp(email):
    """Returns (ok, code, telegram_id_or_None). Caller delivers code
    ONLY to that account email (SMTP) and/or linked Telegram.
    Unknown email: generic failure."""
    email = _norm_email(email)
    if not email:
        return (False, None, None)
    with _auth_lock:
        d = _auth_load(); rec = d.get(email)
        if not rec:
            # Signup step 1: Gmail code before the account exists;
            # placeholder record holds only the hashed OTP.
            rec = {"email": email, "telegram_id": None, "pw_salt": "",
                   "pw_hash": "", "created": _flow_today(),
                   "sessions": {}}
            d[email] = rec
        code = _new_otp(rec); _auth_save(d)
        tg = int(rec["telegram_id"]) if rec.get("telegram_id") else None
        return (True, code, tg)
def _check_otp(rec, code):
    otp = rec.get("otp") or {}
    if not otp or time.time() > otp.get("exp", 0) or otp.get("tries", 0) >= 5:
        return False
    otp["tries"] = otp.get("tries", 0) + 1
    ok = _hmac.compare_digest(_hash_secret(str(code or "").strip(), otp["salt"]), otp["hash"])
    if ok:
        rec.pop("otp", None)
    return ok
def _new_session(rec):
    token = _secrets.token_urlsafe(32)
    rec.setdefault("sessions", {})[_hashlib.sha256(token.encode()).hexdigest()] = time.time() + 7 * 86400
    return token
def auth_set_password(email, otp_code, password, refer_code=""):
    email = _norm_email(email)
    if not email or len(password or "") < 8:
        return (False, None, "weak_password")
    with _auth_lock:
        d = _auth_load(); rec = d.get(email)
        if not rec:
            # App-first signup (no bot link yet): create account.
            rec = {"email": email, "telegram_id": None, "pw_salt": "",
                   "pw_hash": "", "created": _flow_today(), "sessions": {}}
            d[email] = rec
        if rec.get("pw_hash") and not _check_otp(rec, otp_code):
            _auth_save(d)
            return (False, None, "bad_otp")
        elif not rec.get("pw_hash") and (smtp_configured() or otp_code) \
                and not _check_otp(rec, otp_code):
            _auth_save(d)
            return (False, None, "bad_otp")
        _ensure_refer(rec, d)
        if str(refer_code or "").strip() and not rec.get("referred_by"):
            ok, _a, referrer_tg = _apply_refer(d, email, rec, refer_code,
                                               rec.get("telegram_id"))
            if not ok:
                return (False, None, "bad_refer")
            if referrer_tg and rec.get("telegram_id"):
                record_referral(int(rec["telegram_id"]), referrer_tg)
        _claim_refer_bonus(rec, rec.get("telegram_id"))
        salt = _secrets.token_hex(16)
        rec["pw_salt"] = salt; rec["pw_hash"] = _hash_secret(password, salt)
        rec["sessions"] = {}
        token = _new_session(rec); _auth_save(d)
        return (True, token, "ok")
def auth_signup(email, password, refer_code="", otp_code=""):
    """Explicit signup: existing password account -> exists."""
    email = _norm_email(email)
    if not email or len(password or "") < 8:
        return (False, None, "weak_password")
    with _auth_lock:
        rec = _auth_load().get(email)
        if rec and rec.get("pw_hash"):
            return (False, None, "exists")
    return auth_set_password(email, otp_code, password, refer_code)
def auth_login(email, password, otp_code=""):
    """Password login; Gmail OTP required when SMTP is configured,
    otherwise checked only when given. (ok, token, message_key)."""
    email = _norm_email(email)
    with _auth_lock:
        d = _auth_load(); rec = d.get(email) if email else None
        if not rec or not rec.get("pw_hash"):
            return (False, None, "bad_login")
        if not _hmac.compare_digest(_hash_secret(password or "", rec["pw_salt"]), rec["pw_hash"]):
            return (False, None, "bad_login")
        if (smtp_configured() or otp_code) and not _check_otp(rec, otp_code):
            _auth_save(d); return (False, None, "bad_otp")
        token = _new_session(rec); _auth_save(d)
        return (True, token, "ok")
def auth_session_email(token):
    if not token:
        return ""
    h = _hashlib.sha256(str(token).encode()).hexdigest()
    with _auth_lock:
        for email, rec in _auth_load().items():
            exp = (rec.get("sessions") or {}).get(h)
            if exp and time.time() < exp:
                return email
    return ""
def auth_logout(token):
    h = _hashlib.sha256(str(token or "").encode()).hexdigest()
    with _auth_lock:
        d = _auth_load()
        for rec in d.values():
            (rec.get("sessions") or {}).pop(h, None)
        _auth_save(d)
    return True
LOGIN_TEXT = (
    "🔐 লগইন / সাইন আপ (ঐচ্ছিক) — ফ্রি\n"
    "বটে ঢুকতে লগইন লাগবে না। চাইলে অ্যাকাউন্টের জন্য লগইন/সাইন আপ করতে পারো; একবার লগইন করলেই মনে থাকবে, বারবার চাইবে না।\n\n"
    "📝 সাইন আপ ফর্মে লাগবে: ইমেইল + পাসওয়ার্ড + রেফার কোড (ঐচ্ছিক)।\n"
    "🔐 লগইন ফর্মে লাগবে: ইমেইল + পাসওয়ার্ড (+ OTP, যদি চালু থাকে)।\n\n"
    "নিরাপদ নিয়ম:\n"
    "• পাসওয়ার্ড কখনো এই চ্যাটে পাঠাবে না — পাসওয়ার্ড শুধু Mini App-এর ফর্মে বসাবে, আমি চ্যাটে পাসওয়ার্ড নিই না।\n"
    "• বটে শুধু ইমেইল আর রেফার কোড (থাকলে) দাও, অ্যাকাউন্ট তোমার Telegram-এর সাথে যুক্ত হবে, OTP এই চ্যাটে আসবে।\n"
    "• Gmail-এ OTP যাবে শুধু সার্ভারে SMTP সেট থাকলে; না থাকলে OTP Telegram-এই আসবে — ফর্মে সেটা লেখা থাকবে।\n"
    "• পাসওয়ার্ড হ্যাশ করে রাখা হয়, আসল পাসওয়ার্ড কোথাও থাকে না।\n"
    "🎟️ তোমার নিজের রেফার কোড সাইন আপের পর পাবে; বন্ধু ওই কোড দিয়ে সাইন আপ করলে তোমার রেফারেল বাড়বে।\n"
    + REFER_BONUS_NOTE)
def login_keyboard():
    rows = []
    u = miniapp_url()
    if u:
        rows.append([{"text": "📝 লগইন / সাইন আপ ফর্ম খোলো (Gmail+পাসওয়ার্ড+রেফার)", "web_app": {"url": u}}])
    rows.append([{"text": "🆕 সাইন আপ — Gmail + রেফার কোড", "callback_data": "signup_email"},
                 {"text": "🔐 লগইন — Gmail দিয়ে OTP", "callback_data": "login_email"}])
    rows.append([{"text": "✅ ফর্ম শেষ করেছি — লগইন যাচাই করো", "callback_data": "login_verify"}])
    rows.append([{"text": "👥 আমার রেফার কোড / লিংক", "callback_data": "ref"},
                 {"text": "🌐 সব ফিচার", "callback_data": "menu"}])
    return {"inline_keyboard": rows}
def send_login(chat, mode="login"):
    clear_pending(chat); pending_login.pop(chat, None)
    return send_text(chat, LOGIN_TEXT, reply_markup=login_keyboard())
def handle_login_email(chat, text, refer_code="", mode="login"):
    parts = str(text or "").strip().split()
    email = parts[0] if parts else ""
    if not refer_code and len(parts) > 1:
        refer_code = parts[1]
    ok, code, key = auth_register_or_link(email, chat, refer_code)
    if not ok:
        if key == "linked_other":
            send_text(chat, "⚠️ এই ইমেইলটা অন্য Telegram অ্যাকাউন্টের সাথে যুক্ত আছে। নিজের ইমেইল ব্যবহার করো, অথবা সেই Telegram থেকে /login দাও।")
        elif key == "bad_refer":
            send_text(chat, "⚠️ রেফার কোডটা ঠিক নয়। কোড ছাড়াও সাইন আপ করা যায় — আবার শুধু ইমেইলটা পাঠাও, অথবা ঠিক কোডসহ পাঠাও: ইমেইল রেফারকোড")
            pending_login[chat] = {"stage": "email", "mode": mode}
        else:
            send_text(chat, "📧 ইমেইলটা ঠিকমতো লেখো — যেমন: name@example.com\nআবার ইমেইলটা পাঠাও।")
            pending_login[chat] = {"stage": "email", "mode": mode}
        return
    info = auth_account_info(email)
    emailed = send_email_otp(_norm_email(email), code)
    send_text(chat, f"✅ অ্যাকাউন্ট তৈরি/যুক্ত হয়েছে: {_norm_email(email)}\n"
              f"🔑 তোমার OTP: {code}\n"
              + ("📧 OTP তোমার Gmail/ইমেইলেও পাঠানো হয়েছে।\n" if emailed else
                 "📧 Gmail OTP এখন সেট করা নেই, তাই OTP শুধু এই Telegram চ্যাটে দেওয়া হলো।\n")
              + "⏳ কোডটা ১০ মিনিট চলবে, কাউকে দেবে না।\n"
              f"🎟️ তোমার রেফার কোড: {info.get('refer_code','')} "
              f"(রেফারেল: {info.get('referral_count',0)} জন)\n"
              + (f"🎉 রেফার কোডের জন্য +১,০০০ টোকেন ফ্রি পেয়েছো! এখন পয়েন্ট ব্যালেন্স: {points_balance(chat)} টোকেন (মজার টোকেন — টাকা নয়)।\n"
                 if info.get("refer_bonus_awarded") else "")
              + REFER_BONUS_NOTE + "\n"
              "এবার Mini App-এর সাইন আপ ফর্মে ইমেইল + নতুন পাসওয়ার্ড (কমপক্ষে ৮ অক্ষর) + রেফার কোড (থাকলে) + এই OTP বসিয়ে সাইন আপ শেষ করো। পাসওয়ার্ড চ্যাটে পাঠাবে না।\n"
              "ফর্ম শেষ হলে নিচের \"✅ ফর্ম শেষ করেছি — লগইন যাচাই করো\" বাটনে চাপ দাও — লগইন মনে থাকবে। বটে ঢুকতে লগইন লাগে না — Start চাপলেই ঢোকা যায়।",
              reply_markup=login_keyboard())


# ---------- Optional login (entry gate removed 28 Dec 2026) ----------
# Mahadi: no login form at bot entry — anyone can enter without
# login. The ONLY entry gate is the follow gate (YouTube/Facebook/
# TikTok/Telegram channel). Login/signup stays as an optional
# feature (/login, menu button); password never in chat.
LOGGED_IN_FILE = os.path.join(DATA_DIR, "logged_in_users.json")
def _logged_in_load():
    d = _loadj(LOGGED_IN_FILE, {})
    return d if isinstance(d, dict) else {}
def remember_login(chat, email=""):
    d = _logged_in_load()
    d[str(chat)] = {"email": _norm_email(email) or str(email or "")[:120],
                    "ts": int(time.time())}
    tmp = LOGGED_IN_FILE + ".tmp"
    json.dump(d, open(tmp, "w"), ensure_ascii=False); os.replace(tmp, LOGGED_IN_FILE)
def _local_account_for(chat, need_password=True):
    for email, rec in _auth_load().items():
        try:
            if int(rec.get("telegram_id") or 0) == int(chat):
                if need_password and not rec.get("pw_hash"):
                    continue
                return email
        except Exception:
            continue
    return ""
def is_logged_in(chat):
    rec = _logged_in_load().get(str(chat))
    if rec:
        return True
    email = _local_account_for(chat, need_password=True)
    if email:
        remember_login(chat, email)
        return True
    return False
def _remote_login_status(chat):
    """(state, email): state ok|no|unavailable. Render form store."""
    u = miniapp_url()
    if not u:
        return ("unavailable", "")
    try:
        req = urllib.request.Request(
            u.rstrip("/") + "/api/auth/telegram-status",
            data=json.dumps({"telegram_id": int(chat)}).encode(),
            headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=25) as r:
            d = json.loads(r.read().decode() or "{}")
        if d.get("ok"):
            return ("ok", _norm_email(d.get("email", "")))
        return ("no", "")
    except Exception:
        return ("unavailable", "")
def send_login_first(chat, prefix=""):
    # Entry is only the start screen now (Mahadi 29 Dec 2026).
    return send_start_screen(chat, prefix)
def login_gate(chat):
    # No login gate, no follow gate: Start press enters directly.
    return False
def after_login(chat, email=""):
    remember_login(chat, email)
    handle_start_enter(chat)
def handle_login_verify(chat):
    if is_logged_in(chat):
        after_login(chat, (_logged_in_load().get(str(chat)) or {}).get("email", ""))
        return
    state, email = _remote_login_status(chat)
    if state == "ok":
        after_login(chat, email); return
    local = _local_account_for(chat, need_password=False)
    if state == "unavailable" and local:
        after_login(chat, local); return
    send_text(chat, "⚠️ লগইনটা এখনো যাচাই করা যায়নি।\n"
                    "১) Mini App ফর্মে Gmail + পাসওয়ার্ড + রেফার কোড (থাকলে) দিয়ে সাইন আপ/লগইন শেষ করো, অথবা\n"
                    "২) নিচের বাটনে Gmail + রেফার কোড ধাপটা এখানে শেষ করে ফর্মে পাসওয়ার্ড বসাও।\n"
                    "তারপর আবার \"✅ ফর্ম শেষ করেছি\" বাটনে চাপ দাও।",
              reply_markup=login_keyboard())

FLOW_SETTINGS_FILE = os.path.join(DATA_DIR, "flow_settings.json")
FLOW_MODES = {"text": ("✍️ Text-to-Video", "text_to_video"),
              "image": ("🖼 Image-to-Video", "image_to_video"),
              "frames": ("🎞 Frames (প্রথম+শেষ)", "image_to_video"),
              "ingredients": ("🧩 Ingredients (রেফারেন্স ছবি)", "reference_to_video"),
              "edit": ("✏️ Video Edit", "edit"),
              "extend": ("➕ Extend (বাড়াও)", "extend")}
flow_jobs = {}  # chat -> {"images": [bytes], "mode": str}
def flow_settings(chat):
    d = _loadj(FLOW_SETTINGS_FILE, {})
    rec = d.get(str(chat)) if isinstance(d, dict) else None
    out = {"mode": "text", "duration": 10, "aspect": "9:16",
           "resolution": "720p", "last_interaction": ""}
    if isinstance(rec, dict): out.update(rec)
    if out["mode"] not in FLOW_MODES: out["mode"] = "text"
    out["duration"] = max(3, min(15, int(out.get("duration") or 10)))
    if out["aspect"] not in ("9:16", "16:9"): out["aspect"] = "9:16"
    if out["resolution"] not in FLOW_COST_PER_SEC: out["resolution"] = "720p"
    return out
def flow_set(chat, **kw):
    d = _loadj(FLOW_SETTINGS_FILE, {})
    if not isinstance(d, dict): d = {}
    rec = flow_settings(chat); rec.update(kw); d[str(chat)] = rec
    tmp = FLOW_SETTINGS_FILE + ".tmp"
    json.dump(d, open(tmp, "w"), ensure_ascii=False); os.replace(tmp, FLOW_SETTINGS_FILE)
    return rec
def flow_cost(chat):
    st = flow_settings(chat)
    return st["duration"] * FLOW_COST_PER_SEC[st["resolution"]]

def admin_text(chat):
    users=_loadj(USERS_FILE,{}); st=_loadj(STATS_FILE,{}); cfg=load_settings()
    return (f"👑 Admin Panel — Mahadi Ai\n\n👥 Confirmed users: {len(confirmed_users)}\n"
      f"👤 Known users: {len(set(users)|{str(x) for x in confirmed_users})}\n💬 Total messages: {st.get('messages',0)}\n"
      f"📢 Broadcasts: {st.get('broadcasts',0)}\n👥 Total referrals: {len(_load_refs()['referred_by'])}\n"
      f"🧩 নিজের কমান্ড: {len(cfg.get('custom_commands',[]))}টা\n🛠 Maintenance: {'ON' if cfg.get('maintenance') else 'OFF'}\n\n"
      "নিচের বাটন থেকে সব বদলাতে পারবে 👇\n"
      "➕ নতুন কমান্ড: /addcmd নাম | উত্তর\n⚙️ /features  🧩 /cmds  🔧 /settings\n📢 /broadcast মেসেজ\n"
      "🌐 Web admin page private/password-protected (localhost) — password Bertie দেবে, কাউকে দিও না।")
def gate(chat):
    # Mahadi (29 Dec 2026): nothing blocks entry — channel links are
    # shown on the start screen, pressing Start enters directly.
    return False

MINIAPP_URL_FILE=os.path.join(BASE,"miniapp_url.txt")
def miniapp_url():
    u = os.environ.get("MINIAPP_URL", "").strip()
    if u.startswith("https://"): return u
    try:
        u=open(MINIAPP_URL_FILE).read().strip()
        if u.startswith("https://") and "api.trycloudflare.com" not in u: return u
    except Exception: pass
    return None
def menu_keyboard():
    kb=[row[:] for row in MENU["inline_keyboard"]]
    u=miniapp_url()
    if u: kb.insert(0,[{"text":"✨🚀 Mahadi Ai Mini App খোলো 🚀✨","web_app":{"url":u}}])
    return {"inline_keyboard":kb}
def _split_message(text, limit=3900):
    """Split into Telegram-sized chunks at paragraph/sentence/word
    boundaries, preserving ALL text (long stories were silently cut
    at 4000 chars before)."""
    text = text.strip()
    if len(text) <= limit: return [text] if text else []
    chunks = []
    while len(text) > limit:
        cut = text.rfind("\n\n", 0, limit)
        if cut < limit * 0.5: cut = text.rfind("\n", 0, limit)
        if cut < limit * 0.5:
            m = list(re.finditer(r"[।.!?]\s", text[:limit]))
            cut = m[-1].end() - 1 if m else -1
        if cut < limit * 0.5: cut = text.rfind(" ", 0, limit)
        if cut <= 0: cut = len(safe_truncate(text, limit))
        chunks.append(text[:cut].strip()); text = text[cut:].strip()
    if text: chunks.append(text)
    return [c for c in chunks if c]

def send_text(chat, text, menu=False, reply_markup=None, parse_mode=None):
    text = fix_text(text).strip()
    if not text:
        text = "আসসালামু আলাইকুম! আমি Mahadi Ai। বলো, কী করতে পারি?"
    if parse_mode == "HTML" and len(text) > 3900:
        # Chunking would split <code> tags/entities: send plain instead.
        text = html.unescape(re.sub(r"<[^>]+>", "", text)); parse_mode = None
    chunks = _split_message(text)
    result = None
    for i, chunk in enumerate(chunks):
        p = {"chat_id": chat, "text": chunk}
        if parse_mode: p["parse_mode"] = parse_mode
        if i == len(chunks) - 1:  # keyboard only on the last chunk
            if reply_markup is not None:
                p["reply_markup"] = reply_markup if isinstance(reply_markup, str) else json.dumps(reply_markup)
            elif menu: p["reply_markup"] = json.dumps(menu_keyboard())
        try:
            result = api("sendMessage", p)
        except Exception:
            if not parse_mode: raise
            # Broken HTML entities must never lose the message: resend plain.
            p.pop("parse_mode", None)
            p["text"] = html.unescape(re.sub(r"<[^>]+>", "", chunk))
            result = api("sendMessage", p)
    return result
def send_open_app(chat):
    u=miniapp_url()
    if not u:
        return
    api("sendMessage",{"chat_id":chat,"text":"✨🚀 Mahadi Ai Mini App — ছবি, ভিডিও, চ্যাট সব অ্যাপের ভিতরেই! খুলতে নিচের বাটনে চাপ দাও 👇",
      "reply_markup":json.dumps({"inline_keyboard":[[{"text":"✨🚀 Open App 🚀✨","web_app":{"url":u}}]]})})

def typing(chat, action="typing"):
    try: api("sendChatAction", {"chat_id": chat, "action": action}, timeout=15)
    except Exception: pass

# ---------- AI agent ----------
def _salam_for(text):
    """Salam in the script the reply itself uses (no language mixing)."""
    if re.search(r"[\u0980-\u09ff]", text): return "আসসালামু আলাইকুম"
    if re.search(r"[\u0900-\u097f]", text): return "अस्सलामु अलैकुम"
    if re.search(r"[\u0600-\u06ff]", text): return "السلام عليكم"
    return "Assalamu alaikum"

def clean_reply(reply):
    """Hard output guard, whatever the model says: Salam only (never
    Namaste, in any script), never দোস্ত/dost, never busy/try-later in
    any language, no markdown, no wrong identity (Gemini/ChatGPT),
    never address the user as Mahadi, no repeated-loop sentences.
    Code indentation is preserved; only prose around code is cleaned."""
    if not reply: return reply
    reply = fix_text(reply)
    salam = _salam_for(reply)
    for bad in ["নমস্তে", "নমস্কার", "नमस्ते", "नमस्कार", "Namaste", "namaste",
                "NAMASTE", "Namaskar", "namaskar", "NAMASKAR"]:
        reply = reply.replace(bad, salam)
    # Wrong identity: the bot is Mahadi Ai, not Gemini/ChatGPT/etc.
    reply = re.sub(r"(আমি|আমার নাম|নাম)\s*(হলো\s*)?(Gemini|ChatGPT|Claude|Google AI|Meta AI|জেমিনি|চ্যাটজিপিটি)",
                   r"\1 Mahadi Ai", reply, flags=re.I)
    reply = re.sub(r"\b(I am|I'm|my name is)\s+(Gemini|ChatGPT|Claude|Google AI|Meta AI)\b",
                   r"\1 Mahadi Ai", reply, flags=re.I)
    reply = re.sub(r"(मैं|मेरा नाम)\s*(Gemini|ChatGPT|Claude)", r"\1 Mahadi Ai", reply, flags=re.I)
    reply = re.sub(r"(أنا|اسمي)\s*(Gemini|ChatGPT|Claude)", r"\1 Mahadi Ai", reply, flags=re.I)
    reply = re.sub(r"\bmahadi ai\b", "Mahadi Ai", reply, flags=re.I)
    # Never address the user as Mahadi (vocative only; story characters stay).
    reply = re.sub(r"^\s*(?:হে\s+|আরে\s+|hey\s+|hi\s+)?(?:মাহাদি|মেহেদী|Mahadi|Mehedi)\s*[,!।]\s*",
                   "", reply, flags=re.I)
    is_code = ("```" in reply or re.search(
            r"^\s*(def |class |function |import |from |#include|<!DOCTYPE|<html|const |let |var |public |private )",
            reply, re.M) or len(re.findall(r"^(?:    |\t)\S", reply, re.M)) >= 2)
    # Drop দোস্ত/dost vocatives everywhere, noun -> বন্ধু/friend.
    reply = re.sub(r"^\s*(?:আরে\s+|ও\s+|হে\s+|hey\s+|hi\s+)?(?:দোস্তো|দোস্ত|dost)\s*[,!।]?\s*",
                   "", reply, flags=re.I)
    reply = re.sub(r"([,।!?;:\-—(]\s*)(?:আরে\s+)?(?:দোস্তো|দোস্ত|dost)\s*[,!।]\s*",
                   r"\1", reply, flags=re.I)
    reply = re.sub(r"\s+(?:দোস্তো|দোস্ত|dost)\s*[,!]\s*", " ", reply, flags=re.I)
    if not is_code:
        reply = reply.replace("দোস্তো", "বন্ধু").replace("দোস্ত", "বন্ধু")
        reply = re.sub(r"\bdost\b", "friend", reply, flags=re.I)
    # Remove sentences where the BOT says busy / try later / limit, in
    # any language — narrative ব্যস্ত in a story ("মা ব্যস্ত ছিল") stays.
    _busy_re = re.compile(
        r"(আমি|এখন|একটু)\s*(খুব\s*)?ব্যস্ত|ব্যস্ত\s*আছি|পরে আবার\s*(বলো|চেষ্টা|এসো)|"
        r"try again later|I am busy|I'm busy|मैं\s*(बहुत\s*)?व्यस्त|व्यस्त\s*हूँ|"
        r"أنا مشغول|میں مصروف|estoy ocupado|je suis occupé|ich bin beschäftigt|"
        r"free limit (?:is )?(?:over|finished|reached)|limit (?:is )?over", re.I)
    if _busy_re.search(reply):
        parts = re.split(r"(?<=[।.!?\n])\s+", reply)
        kept = [x for x in parts if not _busy_re.search(x)]
        if kept: reply = " ".join(x.strip() for x in kept if x.strip())
    if is_code:
        # Strip fence lines (literal ``` looks broken in plain Telegram),
        # keep the code itself byte-for-byte.
        reply = re.sub(r"^\s*```[a-zA-Z0-9_+.-]*\s*$", "", reply, flags=re.M)
        return reply.strip("\n").rstrip()
    # Markdown -> plain Telegram text.
    reply = re.sub(r"\[([^\]]+)\]\((https?://[^)]+)\)", r"\1 (\2)", reply)
    reply = re.sub(r"\*\*([^*\n]+)\*\*", r"\1", reply)
    reply = re.sub(r"__([^_\n]+)__", r"\1", reply)
    reply = re.sub(r"(?<![\w*])\*([^\s*][^*\n]*[^\s*]|[^\s*])\*(?![\w*])", r"\1", reply)
    reply = re.sub(r"~~([^~\n]+)~~", r"\1", reply)
    reply = re.sub(r"`([^`\n]+)`", r"\1", reply)
    reply = re.sub(r"^\s*#{1,6}\s+", "", reply, flags=re.M)
    reply = re.sub(r"^\s*>\s?", "", reply, flags=re.M)
    reply = re.sub(r"^\s*[-=]{3,}\s*$", "", reply, flags=re.M)
    # Preamble/labels the model adds around the real answer.
    reply = re.sub(r"^(অবশ্যই|নিশ্চয়ই|ঠিক আছে|Of course|Sure|Certainly)[!,।.]?\s+"
                   r"(এখানে|নিচে|here is|here's)[^\n]*[:：]\s*\n?", "", reply, flags=re.I)
    reply = re.sub(r"^\s*(সংশোধিত লেখা|চূড়ান্ত লেখা|Corrected text|Final text)\s*[:：]\s*\n?",
                   "", reply, flags=re.I)
    # Dedupe consecutive identical lines/sentences (model loops).
    lines, seen_prev = [], None
    for ln in reply.split("\n"):
        key = ln.strip()
        if key and key == seen_prev: continue
        lines.append(ln); seen_prev = key or seen_prev
    reply = "\n".join(lines)
    reply = re.sub(r"\s+([।?!,;:])", r"\1", reply)
    reply = re.sub(r"([।?!])(?=[^\s\d।?!,;:])", r"\1 ", reply)
    reply = re.sub(r"[ \t]{2,}", " ", reply)
    reply = re.sub(r"[ \t]*\n[ \t]*", "\n", reply)
    reply = re.sub(r"\n{3,}", "\n\n", reply).strip(" ,")
    return reply.strip()

def _usable(out):
    if not out or len(out.strip()) < 2: return False
    if not re.search(r"[^\W\d_]", out, re.UNICODE): return False  # emoji/punct only
    low = out.strip().lower()
    # Provider-error text, not a legitimate answer ABOUT these topics
    # ("API key কী?" must be answered, not rejected as an error).
    if re.match(r"(error|free limit|payment required|rate limit|too many requests|"
                r"unauthorized|quota exceeded|api key (?:invalid|missing|required)|"
                r"invalid api key|429\b|403\b|401\b)", low):
        return False
    if any(w in low for w in ["lorem ipsum", "as an ai language model",
                              "i cannot fulfill", "[your name]", "[insert",
                              "traceback (most recent call last)"]):
        return False
    if low.startswith(("<!doctype", "<html", '{"error"', "{'error'")):
        return False
    return bool(clean_reply(out))

# ---------- Env-key provider clients (Render) ----------
# Same interfaces as the local connector helpers, but auth comes from
# env vars Mahadi sets himself in the Render dashboard. Used only when
# the env key is present; locally (no env key) the surrogate helpers
# below are used exactly as before. Keys never appear in code/logs.
import base64 as _b64, urllib.error as _urlerr
class _EnvGemini:
    HOST = "generativelanguage.googleapis.com"
    MODELS = {"chat": "gemini-flash-lite-latest", "deep": "gemini-flash-lite-latest",
              "deep_fallback": "gemini-flash-latest", "image": "gemini-2.5-flash-image",
              "music": "lyria-3-clip-preview", "video": "gemini-omni-1.2-flash"}
    class GeminiError(Exception):
        def __init__(self, status, message=""):
            self.status = status
            super().__init__(f"gemini HTTP {status}: {message[:300]}")
    def _key(self):
        k = os.environ.get("GEMINI_API_KEY")
        if not k: raise self.GeminiError(401, "GEMINI_API_KEY env var is not set")
        return k
    def _open(self, req, timeout):
        req.add_header("x-goog-api-key", self._key())
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.read()
        except _urlerr.HTTPError as e:
            raise self.GeminiError(e.code, e.read().decode("utf-8", "replace")) from None
    def call(self, model, contents, system=None, ground=False, modalities=None, timeout=90):
        body = {"contents": contents}
        if system: body["systemInstruction"] = {"parts": [{"text": system}]}
        if ground: body["tools"] = [{"google_search": {}}]
        if modalities: body["generationConfig"] = {"responseModalities": modalities}
        req = urllib.request.Request(
            f"https://{self.HOST}/v1beta/models/{model}:generateContent",
            data=json.dumps(body, ensure_ascii=False).encode("utf-8"),
            headers={"Content-Type": "application/json; charset=utf-8"})
        return json.loads(self._open(req, timeout))
    @staticmethod
    def _parts(d):
        try: return d["candidates"][0]["content"]["parts"]
        except Exception: return []
    def _text(self, d):
        return "".join(p.get("text", "") for p in self._parts(d)).strip()
    def _inline(self, d, prefix):
        for p in self._parts(d):
            inline = p.get("inlineData") or p.get("inline_data") or {}
            mime = inline.get("mimeType") or inline.get("mime_type") or ""
            if inline.get("data") and mime.startswith(prefix):
                return _b64.b64decode(inline["data"]), mime
        return None, None
    def chat(self, msgs, timeout=60):
        system, contents = None, []
        for m in msgs:
            role, text = m.get("role"), str(m.get("content") or "")
            if not text.strip(): continue
            if role == "system": system = (system + "\n" + text) if system else text
            else: contents.append({"role": "model" if role == "assistant" else "user",
                                   "parts": [{"text": text}]})
        if not contents: return ""
        return self._text(self.call(self.MODELS["chat"], contents, system=system, timeout=timeout))
    def deep(self, prompt, timeout=90):
        contents = [{"role": "user", "parts": [{"text": prompt}]}]
        try:
            return self._text(self.call(self.MODELS["deep"], contents, ground=True, timeout=timeout))
        except self.GeminiError as e:
            if e.status in (429, 500, 502, 503, 504):
                return self._text(self.call(self.MODELS["deep_fallback"], contents, ground=True, timeout=timeout))
            raise
    def image(self, prompt, timeout=120):
        d = self.call(self.MODELS["image"], [{"role": "user", "parts": [{"text": prompt}]}],
                      modalities=["TEXT", "IMAGE"], timeout=timeout)
        return self._inline(d, "image/")
    def image_edit(self, image_bytes, mime, prompt, timeout=120):
        parts = [{"inlineData": {"mimeType": mime or "image/jpeg",
                                 "data": _b64.b64encode(image_bytes).decode()}},
                 {"text": prompt}]
        d = self.call(self.MODELS["image"], [{"role": "user", "parts": parts}],
                      modalities=["TEXT", "IMAGE"], timeout=timeout)
        return self._inline(d, "image/")
    @staticmethod
    def _find_video(obj):
        if isinstance(obj, dict):
            if obj.get("type") == "video" and (obj.get("data") or obj.get("uri")): return obj
            for v in obj.values():
                r = _EnvGemini._find_video(v)
                if r: return r
        elif isinstance(obj, list):
            for v in obj:
                r = _EnvGemini._find_video(v)
                if r: return r
        return None
    def video(self, prompt, images=None, video_data=None, video_mime="video/mp4",
              task=None, duration=10, aspect_ratio="9:16", resolution="720p",
              previous_interaction_id=None, timeout=300):
        inp = [{"type": "image", "data": _b64.b64encode(data).decode(),
                "mime_type": mime or "image/jpeg"} for data, mime in (images or [])[:6]]
        if video_data:
            inp.append({"type": "video", "data": _b64.b64encode(video_data).decode(),
                        "mime_type": video_mime or "video/mp4"})
        inp.append({"type": "text", "text": prompt or "Animate this scene cinematically."})
        body = {"model": self.MODELS["video"], "input": inp,
                "response_format": {"type": "video", "aspect_ratio": aspect_ratio,
                                    "resolution": resolution,
                                    "duration": f"{max(3, min(15, int(duration)))}s"}}
        if task: body["generation_config"] = {"video_config": {"task": task}}
        if previous_interaction_id: body["previous_interaction_id"] = previous_interaction_id
        req = urllib.request.Request(f"https://{self.HOST}/v1beta/interactions",
            data=json.dumps(body, ensure_ascii=False).encode("utf-8"),
            headers={"Content-Type": "application/json; charset=utf-8"})
        d = json.loads(self._open(req, timeout))
        iid = d.get("id") if isinstance(d, dict) else None
        v = self._find_video(d)
        if not v: return None, None, iid
        if v.get("data"): return _b64.b64decode(v["data"]), v.get("mime_type") or "video/mp4", iid
        uri = v.get("uri") or ""
        if self.HOST in uri:
            url = uri + ("&" if "?" in uri else "?") + "alt=media"
            return self._open(urllib.request.Request(url), timeout), v.get("mime_type") or "video/mp4", iid
        return None, None, iid
    def music(self, prompt, timeout=180):
        d = self.call(self.MODELS["music"], [{"role": "user", "parts": [{"text": prompt}]}],
                      modalities=["TEXT", "AUDIO"], timeout=timeout)
        return self._inline(d, "audio/")

class _EnvGroq:
    HOST = "api.groq.com"; BASE = f"https://{HOST}/openai/v1"
    class GroqError(Exception):
        def __init__(self, status, message=""):
            self.status = status
            super().__init__(f"groq HTTP {status}: {message[:300]}")
    def transcribe(self, data, filename="voice.ogg", timeout=90):
        key = os.environ.get("GROQ_API_KEY")
        if not key: raise self.GroqError(401, "GROQ_API_KEY env var is not set")
        boundary = "----mahadi" + uuid.uuid4().hex
        parts = []
        for name, value in (("model", "whisper-large-v3-turbo"), ("language", "bn"),
                            ("response_format", "json")):
            parts.append(f"--{boundary}\r\nContent-Disposition: form-data; "
                         f'name="{name}"\r\n\r\n{value}\r\n'.encode())
        parts.append(f"--{boundary}\r\nContent-Disposition: form-data; "
                     f'name="file"; filename="{filename}"\r\n'
                     "Content-Type: audio/ogg\r\n\r\n".encode()
                     + data + f"\r\n--{boundary}--\r\n".encode())
        req = urllib.request.Request(self.BASE + "/audio/transcriptions", data=b"".join(parts),
            headers={"Content-Type": f"multipart/form-data; boundary={boundary}",
                     "Authorization": f"Bearer {key}",
                     "User-Agent": "Mozilla/5.0 MahadiAiBot/1.0", "Accept": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                d = json.loads(r.read())
        except _urlerr.HTTPError as e:
            raise self.GroqError(e.code, e.read().decode("utf-8", "replace")) from None
        return (d.get("text") or "").strip()

class _EnvEleven:
    HOST = "api.elevenlabs.io"
    class ElevenError(Exception):
        def __init__(self, status, msg=""):
            self.status = status; super().__init__(f"elevenlabs HTTP {status}: {msg[:300]}")
    def _open(self, req, timeout=90):
        key = os.environ.get("ELEVENLABS_API_KEY")
        if not key: raise self.ElevenError(401, "ELEVENLABS_API_KEY env var is not set")
        req.add_header("xi-api-key", key)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r: return r.read()
        except _urlerr.HTTPError as e:
            raise self.ElevenError(e.code, e.read().decode("utf-8", "replace")) from None
    def subscription(self):
        return json.loads(self._open(urllib.request.Request(
            f"https://{self.HOST}/v1/user/subscription", headers={"Accept": "application/json"}), 60))
    def voices(self):
        return json.loads(self._open(urllib.request.Request(
            f"https://{self.HOST}/v1/voices", headers={"Accept": "application/json"}), 60)).get("voices", [])
    def tts(self, text, voice_id, model="eleven_multilingual_v2", timeout=120):
        body = json.dumps({"text": text, "model_id": model,
            "voice_settings": {"stability": 0.5, "similarity_boost": 0.75,
                               "style": 0.0, "use_speaker_boost": True}}).encode()
        req = urllib.request.Request(f"https://{self.HOST}/v1/text-to-speech/{voice_id}",
            data=body, headers={"Content-Type": "application/json", "Accept": "audio/mpeg"})
        return self._open(req, timeout)
    def clone_voice(self, name, sample_bytes, filename="sample.ogg", timeout=180):
        boundary = "----mahadi" + uuid.uuid4().hex; parts = []
        def field(n, v):
            parts.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"{n}\"\r\n\r\n{v}\r\n".encode())
        field("name", name); field("description", "Mahadi Ai bot user voice clone")
        parts.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"files\"; filename=\"{filename}\"\r\nContent-Type: audio/ogg\r\n\r\n".encode() + sample_bytes + b"\r\n")
        parts.append(f"--{boundary}--\r\n".encode())
        req = urllib.request.Request(f"https://{self.HOST}/v1/voices/add", data=b"".join(parts),
            headers={"Content-Type": f"multipart/form-data; boundary={boundary}", "Accept": "application/json"})
        return json.loads(self._open(req, timeout).decode())

class _EnvXAI:
    """xAI Grok Imagine video (docs.x.ai): POST /v1/videos/generations
    model grok-imagine-video, poll GET /v1/videos/{request_id}.
    Paid API (~$0.05/sec 480p); key only from XAI_API_KEY env."""
    HOST = "api.x.ai"
    class XAIError(Exception):
        def __init__(self, status, msg=""):
            self.status = status; super().__init__(f"xai HTTP {status}: {msg[:300]}")
    def _open(self, req, timeout=90):
        key = os.environ.get("XAI_API_KEY")
        if not key: raise self.XAIError(401, "XAI_API_KEY env var is not set")
        req.add_header("Authorization", f"Bearer {key}")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r: return r.read()
        except _urlerr.HTTPError as e:
            raise self.XAIError(e.code, e.read().decode("utf-8", "replace")) from None
    @staticmethod
    def _find_url(obj):
        if isinstance(obj, dict):
            for k in ("url", "video_url", "download_url"):
                v = obj.get(k)
                if isinstance(v, str) and v.startswith("http"): return v
            for v in obj.values():
                r = _EnvXAI._find_url(v)
                if r: return r
        elif isinstance(obj, list):
            for v in obj:
                r = _EnvXAI._find_url(v)
                if r: return r
        return None
    def video(self, prompt, image_bytes=None, duration=8, aspect_ratio="9:16",
              resolution="720p", timeout=420, poll_secs=5):
        body = {"model": "grok-imagine-video", "prompt": prompt or "Cinematic video",
                "duration": max(1, min(15, int(duration))),
                "aspect_ratio": aspect_ratio if aspect_ratio in ("9:16","16:9","1:1") else "9:16",
                "resolution": resolution if resolution in ("480p","720p") else "720p"}
        if image_bytes:
            mime = ("image/png" if image_bytes[:8] == b"\x89PNG\r\n\x1a\n"
                    else "image/webp" if image_bytes[:4] == b"RIFF" else "image/jpeg")
            body["image"] = f"data:{mime};base64," + _b64.b64encode(image_bytes).decode()
        req = urllib.request.Request(f"https://{self.HOST}/v1/videos/generations",
            data=json.dumps(body, ensure_ascii=False).encode("utf-8"),
            headers={"Content-Type": "application/json", "Accept": "application/json"})
        d = json.loads(self._open(req, 90))
        rid = d.get("request_id") or d.get("id")
        if not rid: raise self.XAIError(502, "no request_id in xAI response")
        deadline = time.time() + timeout
        while time.time() < deadline:
            time.sleep(poll_secs)
            st = json.loads(self._open(urllib.request.Request(
                f"https://{self.HOST}/v1/videos/{rid}",
                headers={"Accept": "application/json"}), 60))
            status = str(st.get("status") or "").lower()
            if status in ("done", "completed", "succeeded", "success"):
                url = self._find_url(st)
                if not url: raise self.XAIError(502, "done but no video url")
                return urllib.request.urlopen(url, timeout=180).read()
            if status in ("failed", "error", "cancelled", "canceled"):
                raise self.XAIError(502, f"grok video {status}: {str(st)[:200]}")
        raise self.XAIError(504, "grok video timeout")

def grok_video_ready():
    return bool(os.environ.get("XAI_API_KEY"))


def _load_helper(path, name):
    import importlib.util
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    return mod

# ---------- Gemini (custom.gemini connector, surrogate key) ----------
# Helper: ~/workspace/custom-connectors/custom.gemini/bin/gemini.py
# chat gemini-flash-lite-latest (works) / deep + google_search grounding /
# image gemini-2.5-flash-image (may 429) / music lyria-3-clip-preview (try).
# On 429 each mode cools down so users get the fallback instantly instead
# of waiting on a quota error every time. Key never lives in this file.
GEMINI_HELPER = os.path.expanduser(
    "~/workspace/custom-connectors/custom.gemini/bin/gemini.py")
_gemini_mod = None
_gemini_cooldown = {}  # mode -> epoch until which Gemini is skipped

def _gemini():
    global _gemini_mod
    if _gemini_mod is None:
        if os.environ.get("GEMINI_API_KEY") or not os.path.exists(GEMINI_HELPER):
            _gemini_mod = _EnvGemini()
        else:
            _gemini_mod = _load_helper(GEMINI_HELPER, "mahadi_gemini")
    return _gemini_mod

def _gemini_ready(mode):
    return time.time() >= _gemini_cooldown.get(mode, 0)

def _gemini_failed(mode, e):
    status = getattr(e, "status", None)
    secs = 1800 if status == 429 else 300
    if mode in ("chat", "proof") and status == 429: secs = 300
    _gemini_cooldown[mode] = time.time() + secs
    log.warning("gemini %s failed status=%s cooldown=%ss %s", mode, status, secs, e)

def _gemini_chat(msgs):
    if not _gemini_ready("chat"): return None
    try:
        out = _gemini().chat(msgs)
        if _usable(out): return clean_reply(out)
        log.warning("gemini chat unusable reply %r", (out or "")[:120])
    except Exception as e:
        _gemini_failed("chat", e)
    return None

# ---------- Groq Whisper transcription ONLY (not a language brain) ----------
# Old language brains removed at Mahadi's instruction (28 Dec 2026):
# Gemini is the only brain that writes replies, in every language and
# feature. Groq remains solely to transcribe voice messages
# (whisper-large-v3-turbo), with local faster-whisper fallback.
# ElevenLabs stays the voice/clone engine. Key never lives in this file.
GROQ_HELPER = os.path.expanduser(
    "~/workspace/custom-connectors/custom.groq/bin/groq.py")
_groq_mod = None
_groq_cooldown_until = 0.0

def _groq():
    global _groq_mod
    if _groq_mod is None:
        if os.environ.get("GROQ_API_KEY") or not os.path.exists(GROQ_HELPER):
            _groq_mod = _EnvGroq()
        else:
            _groq_mod = _load_helper(GROQ_HELPER, "mahadi_groq")
    return _groq_mod

_CODING_RE = re.compile(
    r"(\bcode\b|\bcoding\b|python|javascript|typescript|\bhtml\b|\bcss\b|"
    r"\bjava\b|\bc\+\+\b|\bphp\b|\bsql\b|programming|programmer|"
    r"\bbug\b|debug|function|algorithm|api key|কোড|প্রোগ্রাম|ওয়েবসাইট বান|"
    r"অ্যাপ বান|সফটওয়্যার|এরর ঠিক|ভুল ঠিক কর.*code)", re.I)

def _looks_coding(text):
    return bool(_CODING_RE.search(text or ""))

# Gemini ONLY language brain (Mahadi 28 Dec 2026: remove old language
# brains, Gemini only primary). Every chat/task/language/feature and
# image/music/deep-search goes to Gemini; if Gemini is limited (429)
# or unavailable, callers use the local/same-language fallback — no
# Groq/Claude/DeepSeek/Pollinations text brain answers instead.
def ai_complete_src(msgs, get_prompt=None, expert=False):
    """(text, source) — Gemini only. expert flag kept for callers;
    coding/expert work also goes to Gemini now."""
    out = _gemini_chat(msgs)
    if out: return out, "gemini"
    return None, None

def ai_complete(msgs, get_prompt=None, expert=False):
    """Gemini-only completion; None if Gemini is limited/unavailable
    (caller then answers locally in the user's language)."""
    return ai_complete_src(msgs, get_prompt, expert=expert)[0]

# ---------- Strict language gate (28 Dec 2026, Mahadi's demand) ----------
# Mahadi: commands sometimes came back with Arabic+Bangla mixed into
# gibberish (হিজিবিজি), and: reply in the same language the user speaks,
# all languages, no mixing. Root cause: the old _bangla_bad() foreign-
# script regex did not include Arabic script at all, and a failed
# proofread still sent the mixed text. Now: detect the user's language
# (script first, then Latin stopwords), require the reply to be that
# one language/script only, retry once demanding that language, then
# deterministically strip foreign-script words/sentences, and only
# then fall back — mixed gibberish is never sent as-is.
_LANG_NAMES = {
 "bn": "Bengali (বাংলা, Bengali script)", "en": "English",
 "hi": "Hindi (हिन्दी, Devanagari script)", "ur": "Urdu (اردو, Urdu script)",
 "ar": "Arabic (العربية, Arabic script)", "fa": "Persian (فارسی)",
 "ps": "Pashto (پښتو)", "es": "Spanish", "fr": "French", "de": "German",
 "pt": "Portuguese", "it": "Italian", "nl": "Dutch", "tr": "Turkish",
 "id": "Indonesian", "ms": "Malay", "vi": "Vietnamese",
 "ru": "Russian (русский, Cyrillic script)", "uk": "Ukrainian",
 "zh": "Chinese (中文)", "ja": "Japanese (日本語)", "ko": "Korean (한국어)",
 "th": "Thai (ไทย)", "he": "Hebrew (עברית)", "el": "Greek (ελληνικά)",
 "ta": "Tamil (தமிழ்)", "te": "Telugu (తెలుగు)", "kn": "Kannada (ಕನ್ನಡ)",
 "ml": "Malayalam (മലയാളം)", "gu": "Gujarati (ગુજરાતી)",
 "pa": "Punjabi (ਪੰਜਾਬੀ)", "or": "Odia (ଓଡ଼ିଆ)", "si": "Sinhala (සිංහල)",
 "my": "Burmese (မြန်မာ)", "km": "Khmer (ខ្មែរ)", "lo": "Lao (ລາວ)",
 "am": "Amharic (አማርኛ)", "ka": "Georgian (ქართული)", "hy": "Armenian (հայերեն)",
 "mr": "Marathi (मराठी)", "ne": "Nepali (नेपाली)",
}
_SCRIPT_RES = [
 ("bengali", r"\u0980-\u09ff"), ("devanagari", r"\u0900-\u097f"),
 ("arabic", r"\u0600-\u06ff\u0750-\u077f\u08a0-\u08ff\ufb50-\ufdff\ufe70-\ufeff"),
 ("cyrillic", r"\u0400-\u04ff"), ("cjk", r"\u4e00-\u9fff"),
 ("hiragana", r"\u3040-\u309f"), ("katakana", r"\u30a0-\u30ff"),
 ("hangul", r"\uac00-\ud7af"), ("thai", r"\u0e00-\u0e7f"),
 ("hebrew", r"\u0590-\u05ff"), ("greek", r"\u0370-\u03ff"),
 ("tamil", r"\u0b80-\u0bff"), ("telugu", r"\u0c00-\u0c7f"),
 ("kannada", r"\u0c80-\u0cff"), ("malayalam", r"\u0d00-\u0d7f"),
 ("gujarati", r"\u0a80-\u0aff"), ("gurmukhi", r"\u0a00-\u0a7f"),
 ("oriya", r"\u0b00-\u0b7f"), ("sinhala", r"\u0d80-\u0dff"),
 ("myanmar", r"\u1000-\u109f"), ("khmer", r"\u1780-\u17ff"),
 ("lao", r"\u0e80-\u0eff"), ("ethiopic", r"\u1200-\u137f"),
 ("georgian", r"\u10a0-\u10ff"), ("armenian", r"\u0530-\u058f"),
 ("latin", r"A-Za-z\u00c0-\u024f\u1e00-\u1eff"),
]
_SCRIPT_OF_LANG = {
 "bn": {"bengali"}, "hi": {"devanagari"}, "mr": {"devanagari"},
 "ne": {"devanagari"}, "ar": {"arabic"}, "ur": {"arabic"},
 "fa": {"arabic"}, "ps": {"arabic"}, "ru": {"cyrillic"},
 "uk": {"cyrillic"}, "zh": {"cjk"}, "ja": {"hiragana", "katakana", "cjk"},
 "ko": {"hangul"}, "th": {"thai"}, "he": {"hebrew"}, "el": {"greek"},
 "ta": {"tamil"}, "te": {"telugu"}, "kn": {"kannada"}, "ml": {"malayalam"},
 "gu": {"gujarati"}, "pa": {"gurmukhi"}, "or": {"oriya"},
 "si": {"sinhala"}, "my": {"myanmar"}, "km": {"khmer"}, "lo": {"lao"},
 "am": {"ethiopic"}, "ka": {"georgian"}, "hy": {"armenian"},
}
_LATIN_LANGS = {"en", "es", "fr", "de", "pt", "it", "nl", "tr", "id", "ms", "vi"}
# Stopword scoring for Latin-script languages (incl. Roman Bangla/Hindi,
# which map to bn/hi so the reply uses the proper script, unmixed).
_LATIN_STOP = {
 "bn": "ami tumi tui apni amar tomar kemon acho achi bhalo valo ki na hobe korbo bolbo dao dau bolo likho banao chao chai ekta arekta keno kokhon kothay kivabe kintu ar ebong theke diye jonno sathe khub onek ajke kalke ekhon pore age jai jabo asbo khabo porbo shunbo dekho suno bujhso bujhlam thik ache accha assa hmm".split(),
 "hi": "main tum aap mera tumhara kaisa kaise ho hai hain nahi karo bolo likho banao chahiye kyun kab kahan lekin aur se ke ki ka mein bhi bahut aaj kal abhi phir pehle jaunga aaunga khaunga padho suno samjho theek hai accha".split(),
 "en": "the a an and or but if then what why how when where who which is are was were do does did can could will would should i you he she we they my your me him her us them this that with for from about please tell write make give".split(),
 "es": "el la los las un una unos unas y o pero si que qué cómo cuando donde quién es son está están yo tú él ella nosotros mi tu me te con para por favor dime escribe haz gracias hola".split(),
 "fr": "le la les un une des et ou mais si que quoi comment quand où qui est sont je tu il elle nous vous mon ton me te avec pour merci bonjour écris fais dis".split(),
 "de": "der die das ein eine und oder aber wenn was wie wann wo wer ist sind ich du er sie wir mein dein mit für bitte schreib mach sag danke hallo nicht auch".split(),
 "pt": "o a os as um uma uns umas e ou mas se que como quando onde quem é são eu você ele ela nós meu seu com para por favor escreve faz diz obrigado olá não".split(),
 "it": "il lo la i gli le un una e o ma se che come quando dove chi è sono io tu lui lei noi mio tuo con per favore scrivi fai dimmi grazie ciao non".split(),
 "nl": "de het een en of maar als wat hoe wanneer waar wie is zijn ik jij hij zij wij mijn jouw met voor alsjeblieft schrijf maak vertel dank je hallo niet".split(),
 "tr": "bir ve veya ama eğer ne nasıl ne zaman nerede kimdir ben sen o biz siz benim senin ile için lütfen yaz yap söyle teşekkür merhaba değil çok".split(),
 "id": "yang dan atau tetapi jika apa bagaimana kapan di mana siapa adalah saya kamu dia kami mereka untuk dengan tolong tulis buat katakan terima kasih halo tidak sangat".split(),
 "ms": "yang dan atau tetapi jika apa bagaimana bila di mana siapa adalah saya awak dia kami mereka untuk dengan tolong tulis buat beritahu terima kasih halo tidak sangat".split(),
 "vi": "và hoặc nhưng nếu gì thế nào khi đâu ai là tôi bạn anh chị chúng họ cho với xin viết làm nói cảm ơn chào không rất".split(),
}
_GREET_LANG = {"hello": "en", "hi": "en", "hey": "en", "thanks": "en",
 "thank": "en", "please": "en", "sorry": "en", "yes": "en", "no": "en",
 "ok": "en", "okay": "en", "bye": "en", "good": "en", "great": "en",
 "welcome": "en", "help": "en", "hola": "es",
 "bonjour": "fr", "hallo": "de", "ciao": "it", "ola": "pt", "olá": "pt",
 "merhaba": "tr", "halo": "id", "xin": "vi"}
_EXPLICIT_LANG = [
 ("bn", r"bangla|bengali|বাংলা"), ("en", r"english|ইংরেজি|ইংলিশ"),
 ("hi", r"hindi|হিন্দি|हिन्दी|हिंदी"), ("ur", r"urdu|উর্দু|اردو"),
 ("ar", r"arabic|আরবি|العربية|عربي"), ("fa", r"persian|farsi|ফারসি"),
 ("es", r"spanish|স্প্যানিশ|español"), ("fr", r"french|ফরাসি|français"),
 ("de", r"german|জার্মান|deutsch"), ("pt", r"portuguese|পর্তুগিজ|português"),
 ("it", r"italian|ইতালীয়|italiano"), ("ru", r"russian|রুশ|русский"),
 ("zh", r"chinese|চীনা|中文"), ("ja", r"japanese|জাপানি|日本語"),
 ("ko", r"korean|কোরিয়ান|한국어"), ("tr", r"turkish|তুর্কি|türkçe"),
 ("id", r"indonesian|ইন্দোনেশীয়"), ("th", r"thai|থাই"),
 ("ta", r"tamil|তামিল"), ("te", r"telugu|তেলুগু"),
 ("gu", r"gujarati|গুজরাটি"), ("pa", r"punjabi|পাঞ্জাবি"),
 ("mr", r"marathi|মারাঠি"), ("ne", r"nepali|নেপালি"),
]

def _script_counts(text):
    # Letters only: punctuation like Bengali danda । (U+0964, in the
    # Devanagari block) or Arabic ؟ must not count as foreign script.
    letters = "".join(c for c in (text or "") if unicodedata.category(c).startswith("L"))
    counts = {}
    for name, cls in _SCRIPT_RES:
        n = len(re.findall("[" + cls + "]", letters))
        if n: counts[name] = n
    return counts

def _explicit_language(text):
    """Language the user explicitly asked to reply/write in, else None.
    A topic ABOUT a language (আরবি ভাষার ইতিহাস) is not a request to
    reply in it, so a language name needs an in/তে/ভাষায়/speak/write
    context or a leading 'english:' style prefix."""
    t = (text or "").strip().lower()
    if not t: return None
    for code, pat in _EXPLICIT_LANG:
        if re.match(r"^(?:%s)\s*[:：]" % pat, t): return code
        if re.search(r"(?:in|into|to)\s+(?:%s)\b" % pat, t): return code
        if re.search(r"(?:%s)\s*(?:e|te|tey|mein|me|moh|ভাষায়|তে|য়|এ)(?![a-z])" % pat, t) and \
           re.search(r"bolo|bolun|likho|likhun|dao|dau|banao|বলো|বলুন|লেখো|লিখো|দাও|বানাও|reply|answer|write|speak|translate|অনুবাদ", t):
            return code
        if re.search(r"(?:%s)\s*(?:ভাষায়|তে|য়)\s*(?:বলো|বলুন|লেখো|লিখো|দাও|বানাও|উত্তর)", t):
            return code
        if re.search(r"(?:reply|answer|write|speak|bolo|likho|বলো|লেখো)\s+(?:in\s+)?(?:%s)\b" % pat, t):
            return code
    return None

def _latin_scores(text):
    toks = re.findall(r"[a-zà-ÿā-ſ']+", (text or "").lower())
    return {code: sum(1 for tok in toks if tok in set(words))
            for code, words in _LATIN_STOP.items()}

def _latin_language(text):
    toks = re.findall(r"[a-zà-ÿā-ſ']+", (text or "").lower())
    if not toks: return None
    if len(toks) <= 2 and toks[0] in _GREET_LANG: return _GREET_LANG[toks[0]]
    scores = {}
    for code, words in _LATIN_STOP.items():
        wset = set(words)
        scores[code] = sum(1 for tok in toks if tok in wset)
    t = (text or "").lower()
    if re.search(r"[ñ¿¡]", t): scores["es"] = scores.get("es", 0) + 3
    if re.search(r"[çğış]", t): scores["tr"] = scores.get("tr", 0) + 3
    if re.search(r"[ãõ]", t): scores["pt"] = scores.get("pt", 0) + 3
    if re.search(r"[äöüß]", t): scores["de"] = scores.get("de", 0) + 2
    if re.search(r"[àâçéèêëîïôûù]", t): scores["fr"] = scores.get("fr", 0) + 1
    best = max(scores, key=lambda c: scores[c]) if scores else None
    if best and scores[best] >= 1 and (len(toks) <= 3 or scores[best] >= 2):
        # id/ms share most stopwords; default id unless Malay markers
        if best == "ms" and not re.search(r"\b(awak|beritahu|bila)\b", t): return "id"
        return best
    # Plain Latin words with no stopword hit: most likely English.
    if len(toks) >= 2: return "en"
    return None

def detect_user_language(text, default="bn"):
    """Same-language mirroring: explicit request > dominant script >
    Latin stopwords > default (Bengali for ambiguous/short input)."""
    explicit = _explicit_language(text)
    if explicit: return explicit
    t = re.sub(r"^/\w+(?:@\w+)?\s*", "", (text or "").strip())
    t = re.sub(r"https?://\S+", " ", t)
    counts = _script_counts(t)
    if not counts: return default
    total = sum(counts.values())
    script, n = max(counts.items(), key=lambda kv: kv[1])
    if script != "latin" and n >= 1 and n >= total * 0.4:
        if script == "bengali": return "bn"
        if script == "devanagari": return "hi"
        if script == "arabic":
            if re.search(r"[\u0679\u0688\u0691\u06d2\u06be\u06c1]", t): return "ur"
            if re.search(r"[\u067e\u0686\u06af\u0698]", t): return "fa"
            if re.search(r"[\u067c\u0681\u0685\u0696\u06b3]", t): return "ps"
            return "ar"
        for code, scripts in _SCRIPT_OF_LANG.items():
            if script in scripts: return code
        return default
    if script == "latin":
        return _latin_language(t) or default
    return default

def _lang_instruction(code, kind=None):
    name = _LANG_NAMES.get(code, code)
    extra = ""
    if kind == "code":
        extra = " Code itself stays code; comments and labels must be in that language."
    elif kind in ("hashtag", "keyword"):
        extra = " Hashtags/keywords may mix Bengali and English only; no other language or script."
    elif kind == "prompt" and code == "bn":
        extra = (" Labelled Bengali section first, then labelled English section is allowed for this prompt feature;"
                 " no third language or foreign script anywhere.")
    return ("FINAL LANGUAGE RULE (strict, no mixing): Output ONLY in " + name + ". "
            "Do not mix any other language or script into the reply — especially no Arabic/Urdu/Hindi letters inside Bengali, "
            "and no Bengali inside another language. Proper names, URLs, code and hashtags may keep their original form." + extra)

def _strip_exempt(text):
    t = re.sub(r"```.*?```", " ", text or "", flags=re.S)
    t = re.sub(r"`[^`]*`", " ", t)
    t = re.sub(r"https?://\S+|www\.\S+", " ", t)
    t = re.sub(r"#\S+", " ", t)          # hashtags are exempt from mixing
    t = re.sub(r"Mahadi Ai", " ", t)     # bot's own name
    return t

def _language_bad(out, target="bn", kind=None):
    """True if out is not purely the target language/script."""
    if not out or not out.strip(): return True
    t = _strip_exempt(out)
    counts = _script_counts(t)
    if not counts: return False  # numbers/emoji only
    total = sum(counts.values())
    bilingual_ok = kind in ("hashtag", "keyword") or (kind == "prompt" and target == "bn")
    if bilingual_ok:
        # Bengali+English only; any third script (Arabic etc.) is gibberish.
        return any(sc not in ("bengali", "latin") for sc in counts)
    if kind == "code":
        # Code is Latin by nature; comments/labels in target script.
        # Only a third script (Arabic/Hindi/etc. gibberish) is bad.
        allowed = _SCRIPT_OF_LANG.get(target, {"bengali"}) | {"latin"}
        return any(sc not in allowed for sc in counts)
    if target in _LATIN_LANGS:
        if any(sc != "latin" for sc in counts): return True
        # Strict same-language: Roman Bangla/Hindi inside an English
        # reply is mixing too, and so is another Latin language when
        # its stopwords clearly dominate.
        scores = _latin_scores(t)
        detected = _latin_language(t)
        if detected and detected != target and scores.get(detected, 0) >= 2 \
                and scores.get(detected, 0) > scores.get(target, 0):
            return True
        return False
    allowed = _SCRIPT_OF_LANG.get(target, {"bengali"})
    foreign = {sc: n for sc, n in counts.items() if sc not in allowed and sc != "latin"}
    if foreign: return True  # e.g. Arabic letters inside a Bengali reply
    target_letters = sum(counts.get(sc, 0) for sc in allowed)
    if target_letters < total * 0.5: return True
    # Arabic-script languages are distinct: Urdu letters in an Arabic
    # reply (or Persian letters in Urdu) are mixing.
    if target == "ar" and re.search(r"[\u0679\u0688\u0691\u06d2\u06be\u06c1\u067e\u0686\u06af\u0698]", t):
        return True
    if target == "ur" and re.search(r"[\u067e\u0686\u06af\u0698]", t):
        return True
    latin_words = len(re.findall(r"[A-Za-z]{3,}", t))
    target_words = max(1, len(re.findall(r"\S+", t)) - latin_words)
    # Only proper names/technical terms may stay Latin: a whole English
    # sentence inside Bengali is mixing and must be rewritten.
    limit = max(8, target_words * 0.4) if kind in ("caption", "title") else max(4, target_words * 0.18)
    if latin_words > limit: return True
    if target == "bn" and len(re.findall(
            r"\b(ami|tumi|kemon|acho|bhalo|hobe|korbo|bolbo|dao|banao)\b", t, re.I)) >= 2:
        return True  # Roman Bangla mixed into Bengali script
    return False

def _bangla_bad(out):
    """Back-compat wrapper: strict Bengali-only check (Arabic/Urdu/
    Hindi/any foreign script inside Bangla is now caught)."""
    return _language_bad(out, "bn")

def _salvage_language(out, target="bn", kind=None):
    """Deterministically remove foreign-script words/sentences so a
    mixed reply becomes clean target-language text, or None."""
    if not out: return None
    allowed = _SCRIPT_OF_LANG.get(target, {"bengali"})
    if target in _LATIN_LANGS: allowed = {"latin"}
    def word_foreign(w):
        return any(sc not in allowed and sc != "latin" for sc in _script_counts(_strip_exempt(w)))
    cleaned = "\n".join(" ".join(w for w in ln.split(" ") if not word_foreign(w))
                        for ln in out.split("\n"))
    cleaned = re.sub(r"[ \t]{2,}", " ", cleaned)
    cleaned = re.sub(r"\n{3,}", "\n\n", cleaned)
    cleaned = re.sub(r"\s+([।?!,;:])", r"\1", cleaned).strip(" ,;:")
    if cleaned and not _language_bad(cleaned, target, kind) and \
            len(cleaned) >= max(12, len(out.strip()) * 0.35):
        return clean_reply(cleaned)
    # Sentence-level salvage for longer pieces
    parts = re.split(r"(?<=[।.!?\n])\s+", out)
    kept = [p for p in parts if p.strip() and not _language_bad(p, target, kind)]
    joined = " ".join(kept).strip()
    if joined and not _language_bad(joined, target, kind) and \
            len(joined) >= max(20, len(out.strip()) * 0.35):
        return clean_reply(joined)
    return None

def _enforce_language(out, target, msgs, prompt, kind=None):
    """Gate every AI reply: pure target language, or one strict retry,
    or salvaged clean text, or None (caller uses same-language local
    fallback). Mixed gibberish never reaches the user."""
    if not out: return None
    out = clean_reply(out)
    if not _language_bad(out, target, kind): return out
    log.warning("language gate: mixed/wrong language target=%s kind=%s %r",
                target, kind, out[:120])
    retry_msgs = list(msgs or []) + [{"role": "user", "content":
        "Your previous reply mixed languages/scripts, which is forbidden. "
        + _lang_instruction(target, kind) +
        "\nRewrite the complete answer to this request in that one language only:\n" + (prompt or "")[:1500]}]
    try:
        retry = ai_complete(retry_msgs, None, expert=(kind == "code"))
    except Exception as e:
        log.warning("language gate retry %s", e); retry = None
    if retry and not _language_bad(clean_reply(retry), target, kind):
        return clean_reply(retry)
    for cand in (retry, out):
        salvaged = _salvage_language(cand or "", target, kind)
        if salvaged: return salvaged
    return None

_FALLBACK_LANG = {
 "bn": "আসসালামু আলাইকুম! আমি Mahadi Ai। তোমার কথাটা আরেকটু সহজ করে বলো, আমি বাংলাতেই উত্তর দিচ্ছি।",
 "en": "Assalamu alaikum! I am Mahadi Ai. Please say that a little more simply and I will answer in English.",
 "hi": "अस्सलामु अलैकुम! मैं Mahadi Ai हूँ। कृपया थोड़ा आसान शब्दों में कहो, मैं हिन्दी में ही जवाब दूँगा।",
 "ur": "السلام علیکم! میں Mahadi Ai ہوں۔ براہ کرم تھوڑا آسان الفاظ میں کہو، میں اردو میں ہی جواب دوں گا۔",
 "ar": "السلام عليكم! أنا Mahadi Ai. من فضلك قل ذلك بكلمات أبسط وسأجيب بالعربية.",
 "es": "¡Assalamu alaikum! Soy Mahadi Ai. Dilo con palabras más simples y te responderé en español.",
 "fr": "Assalamu alaikum ! Je suis Mahadi Ai. Dis-le avec des mots plus simples et je répondrai en français.",
 "de": "Assalamu alaikum! Ich bin Mahadi Ai. Sag es bitte einfacher, dann antworte ich auf Deutsch.",
 "pt": "Assalamu alaikum! Eu sou Mahadi Ai. Diz de forma mais simples e respondo em português.",
 "it": "Assalamu alaikum! Sono Mahadi Ai. Dillo in modo più semplice e risponderò in italiano.",
 "tr": "Assalamu alaikum! Ben Mahadi Ai. Lütfen daha basit söyle, Türkçe cevap vereyim.",
 "id": "Assalamu alaikum! Saya Mahadi Ai. Tolong katakan lebih sederhana, saya akan menjawab dalam bahasa Indonesia.",
 "ru": "Ассаламу алейкум! Я Mahadi Ai. Скажи, пожалуйста, проще, и я отвечу по-русски.",
 "zh": "Assalamu alaikum！我是 Mahadi Ai。请说得简单一点，我会用中文回答。",
 "ja": "Assalamu alaikum！私は Mahadi Ai です。もう少し簡単に言ってください。日本語で答えます。",
 "ko": "Assalamu alaikum! 저는 Mahadi Ai입니다. 조금 더 쉽게 말해 주세요. 한국어로 답하겠습니다.",
}
def _fallback_reply(target):
    return _FALLBACK_LANG.get(target, _FALLBACK_LANG["en"])

def _ai_strict_bangla(msgs, prompt):
    """Back-compat: one strict Bengali-only retry."""
    retry_msgs = list(msgs or []) + [{"role": "user", "content":
        _lang_instruction("bn") + "\nRewrite the complete answer in Bengali only:\n" + (prompt or "")[:1500]}]
    out = ai_complete(retry_msgs, None)
    if out and not _bangla_bad(clean_reply(out)): return clean_reply(out)
    return _salvage_language(out or "", "bn")

# ---------- Gemini proofread gate (28 Dec 2026, Mahadi's demand) ----------
# Mahadi: "লেখার মধ্যে কেন ভুল হয়... জেমিনির মতন নির্ভুল বাংলা, কোনো ভুল
# না হয়, যে কমান্ড দিবে সে রেসপন্স করবে ব্রেইন দিয়ে।" So every
# long-form Bangla piece (story/script/study/quiz/caption/title/deep
# search) gets a second Gemini pass that proofreads spelling/grammar
# and checks the reply truly matches the command; chat replies get it
# when they came from the weaker free model or look suspicious.
# Deterministic fix_text() spelling fixes run on everything regardless.
# Mahadi 29 Dec 2026: Gemini proofread EVERYWHERE text is written —
# every AI feature kind, not only long-form. Code is exempt (proofread
# would mangle code; its comments are language-gated instead).
PROOF_KINDS = {"story", "script", "study", "quiz", "caption", "title",
               "deepsearch", "chat", "prompt", "keyword", "hashtag",
               "skill", "translate", "vids", "transcript"}
PROOF_SYSTEM = (
 "You are an expert Bengali proofreader and editor (শুদ্ধ বাংলা বিশেষজ্ঞ). "
 "You receive a user's request/command and a draft reply. Silently check with your brain: "
 "does the draft truly answer that exact request/command, with the right format, item count and a complete ending? "
 "Then output ONLY the corrected final text: fix EVERY Bengali spelling, grammar, conjunct, spacing and punctuation mistake; "
 "make the language beautiful, natural and literary where fitting; complete or fix any part that does not match the request. "
 "Preserve the meaning, facts, numbers, names, URLs, hashtags, emojis, line structure and length: "
 "stay within about 25% of the draft length, do not add new scenes, paragraphs or invented details, and do not shorten it either. "
 "You are correcting and polishing the draft itself, not writing a new piece. "
 "Output Bengali script only: translate or remove any Arabic/Urdu/Hindi/foreign-script word or letter that slipped into the draft — "
 "never leave two scripts mixed. Keep necessary English terms/hashtags as they are. No preamble, no explanation, no 'সংশোধিত লেখা:' label. "
 "Greet only with আসসালামু আলাইকুম if a greeting is present; never Namaste/নমস্তে; never call the user দোস্ত; never say ব্যস্ত.")

def _text_suspicious(out, target="bn"):
    """Signs any-language reply needs a proofread/rewrite pass."""
    if not out: return False
    if _language_bad(out, target): return True
    if "**" in out or re.search(r"^\s*#{1,6}\s", out, re.M): return True
    if re.search(r"\[(?:your|insert|name|topic)[^\]]*\]|lorem ipsum", out, re.I):
        return True
    # immediate word repeat (except correct reduplication)
    for w in re.findall(r"(?<!\w)(\w{2,}) \1(?!\w)", out, re.I | re.UNICODE):
        if w.lower() not in ("ধীরে", "আস্তে", "এক", "বার", "হাসতে", "কাঁদতে",
                             "দেখতে", "বলতে", "শুনতে", "যেতে", "আসতে", "খেতে",
                             "পড়তে", "লিখতে", "করতে", "থাকতে", "হতে", "ছোট",
                             "বড়", "ভালো", "had", "that", "very", "no", "ha"):
            return True
    if len(out) > 350 and not re.search(r"[।.!?؟\n]", out): return True
    # half-finished ending
    if re.search(r"(,|;|:|—|\bএবং|\band|\bthe|\bকিন্তু|\bতাই)\s*$", out.strip(), re.I):
        return True
    return False

def _bangla_suspicious(out):
    """Cheap signs a reply needs the proofread pass even from Gemini."""
    if not out: return False
    if _bangla_bad(out): return True
    if re.search(r"\b(ami|tumi|kemon|acho|bhalo|ki|na|hobe|korbo|bolbo)\b", out, re.I):
        return True  # Roman-Bangla mixed into a Bangla reply
    if re.search(r"([\u0980-\u09ff]{2,}) \1(?![\u0980-\u09ff])", out):
        # immediate repeat, except correct Bangla reduplication
        for w in re.findall(r"([\u0980-\u09ff]{2,}) \1(?![\u0980-\u09ff])", out):
            if w not in ("ধীরে", "আস্তে", "এক", "বার", "হাসতে", "কাঁদতে", "দেখতে", "বলতে", "শুনতে", "যেতে", "আসতে", "খেতে", "পড়তে", "লিখতে", "করতে", "থাকতে", "হতে", "দিতে", "নিতে", "ছোট", "বড়", "ভালো", "মন্দ", "নতুন", "পুরোনো"):
                return True
    # very long sentence with no sentence punctuation at all
    if len(out) > 350 and not re.search(r"[।?!\n]", out):
        return True
    return False

def proofread_bangla(text, request="", kind=None):
    """Second Gemini pass: proofread + command-match check.
    Returns corrected text, or the original cleaned text if Gemini is
    unavailable/in cooldown or its correction fails validation.
    Never blocks the reply and never says 'busy'."""
    original = clean_reply(text or "")
    if not original or "```" in original:
        return original
    if _language_bad(original, "bn", kind):
        salvaged = _salvage_language(original, "bn", kind)
        if salvaged: original = salvaged
    if not re.search(r"[\u0980-\u09ff]", original):
        return original if not _language_bad(original, "bn", kind) else ""
    if not _gemini_ready("proof"):
        return original
    extra = ""
    if kind == "story":
        extra = (" This is a story: polish its existing sentences into beautiful literary Bangla "
                 "(vivid words, natural dialogue already present, warm emotion) without adding new scenes; "
                 "keep the title, paragraph order and the final 'শিক্ষা:' line.")
    elif kind in ("script", "caption", "title", "quiz", "study"):
        extra = " Keep the exact structure, labels, numbering and item count of the draft."
    msgs = [{"role": "system", "content": PROOF_SYSTEM + extra},
            {"role": "user", "content":
             "ব্যবহারকারীর অনুরোধ/কমান্ড:\n" + (request or "(সাধারণ চ্যাট)")[:1200] +
             "\n\nখসড়া উত্তর (এটাই সংশোধন করে শুধু চূড়ান্ত লেখাটা দাও):\n" + original[:6000]}]
    try:
        out = _gemini().chat(msgs, timeout=75)
    except Exception as e:
        _gemini_failed("proof", e)
        return original if not _language_bad(original, "bn", kind) else (_salvage_language(original, "bn", kind) or "")
    if not out or not _usable(out):
        return original if not _language_bad(original, "bn", kind) else (_salvage_language(original, "bn", kind) or "")
    out = re.sub(r"\*\*([^*\n]+)\*\*", r"\1", clean_reply(out))
    # Validation: reject a correction that mangles the piece or mixes
    # scripts — even if the draft was already mixed (old bug: both bad
    # meant the mixed correction was sent).
    if _language_bad(out, "bn", kind):
        if not _language_bad(original, "bn", kind): return original
        return _salvage_language(out, "bn", kind) or _salvage_language(original, "bn", kind) or ""
    ratio = len(out) / max(1, len(original))
    if ratio < 0.55 or ratio > 1.8:
        log.warning("proofread rejected: length ratio %.2f kind=%s", ratio, kind)
        return original
    for token_re in (r"https?://\S+", r"#[^\s#]+"):
        missing = [t for t in re.findall(token_re, original) if t not in out]
        if missing:
            log.warning("proofread rejected: lost %s", missing[:3])
            return original
    if out != original:
        log.info("proofread gate fixed reply kind=%s %d->%d chars", kind, len(original), len(out))
    return out

def proofread_text(text, request="", kind=None, target="bn"):
    """Proofread in the SAME language as the reply, whatever it is.
    Bengali uses the specialist gate; other languages get a Gemini
    pass validated by the strict language gate. Never blocks."""
    if target == "bn":
        return proofread_bangla(text, request=request, kind=kind)
    original = clean_reply(text or "")
    if not original or "```" in original or kind == "code":
        return original
    if _language_bad(original, target, kind):
        salvaged = _salvage_language(original, target, kind)
        if salvaged: original = salvaged
    if not _gemini_ready("proof"):
        return original
    name = _LANG_NAMES.get(target, target)
    msgs = [{"role": "system", "content":
             "You are an expert proofreader of " + name + ". Output ONLY the "
             "corrected final text in " + name + " only — one language, one "
             "script, never mixed with any other language. Fix every spelling, "
             "grammar and punctuation mistake, check it truly answers the "
             "request with the right format/count and a complete ending. "
             "Preserve meaning, facts, numbers, names, URLs, hashtags, line "
             "structure and length (within about 25%). No preamble, no label. "
             "Never say Namaste, never say you are busy."},
            {"role": "user", "content":
             "Request:\n" + (request or "")[:1200] +
             "\n\nDraft (correct this, output only the final text):\n" + original[:6000]}]
    try:
        out = _gemini().chat(msgs, timeout=75)
    except Exception as e:
        _gemini_failed("proof", e); return original
    if not out or not _usable(out): return original
    out = clean_reply(out)
    if _language_bad(out, target, kind): return original
    ratio = len(out) / max(1, len(original))
    if ratio < 0.55 or ratio > 1.8: return original
    for token_re in (r"https?://\S+", r"#[^\s#]+", r"\d+(?:[.,]\d+)?"):
        missing = [t for t in re.findall(token_re, original) if t not in out]
        if missing: return original
    return out

def wiki_answer(topic):
    """Factual fallback from Bengali (then English) Wikipedia."""
    topic = re.sub(r"[?।!]+$", "", (topic or "").strip())
    if len(topic) < 3: return None
    for lang in (("en",) if detect_user_language(topic, default="bn") == "en" else ("bn",)):
        try:
            q = urllib.parse.urlencode({"action": "query", "generator": "search",
                "gsrsearch": topic, "gsrlimit": 1, "prop": "extracts",
                "exintro": 1, "explaintext": 1, "exchars": 700, "format": "json"})
            req = urllib.request.Request(f"https://{lang}.wikipedia.org/w/api.php?{q}",
                                         headers={"User-Agent": "MahadiAiBot/1.0"})
            d = json.loads(urllib.request.urlopen(req, timeout=20).read())
            pages = list((d.get("query") or {}).get("pages", {}).values())
            if pages:
                ex = re.sub(r"\s+", " ", pages[0].get("extract") or "").replace("()", "").strip()
                if len(ex) > 60:
                    return safe_truncate(ex, 650) + "…"
        except Exception as e:
            log.warning("wiki %s %s", lang, e)
    return None

def identity_reply(text, target=None):
    """Deterministic name/greeting answers, in the user's own language."""
    target = target or detect_user_language(text)
    t = text.strip().lower()
    name_q = ["তোমার নাম", "তোর নাম", "আপনার নাম", "তুমি কে", "তুই কে", "আপনি কে",
              "tomar nam", "tumar nam", "your name", "who are you", "nam ki", "নাম কি", "নাম কী",
              "tumhara naam", "aapka naam", "तुम्हारा नाम", "आपका नाम", "تمہارا نام", "آپ کا نام",
              "ما اسمك", "من أنت", "como te llamas", "cómo te llamas", "comment tu t'appelles",
              "wie heißt du", "qual é o seu nome", "come ti chiami", "adın ne", "siapa namamu",
              "как тебя зовут", "你叫什么", "あなたの名前", "이름이 뭐"]
    # "তোমার নাম কীভাবে লিখতে হয়?" is a how-to question, not a name ask.
    if re.search(r"কীভাবে|কিভাবে|how to|how do|কেন|why", t):
        name_q = []
    if any(re.search(r"(?<![\u0980-\u09ffa-z])" + re.escape(w) + r"(?![\u0980-\u09ffa-z])", t) for w in name_q):
        return {"bn": "আসসালামু আলাইকুম! আমার নাম Mahadi Ai 🤖 — তোমার নিজের AI এজেন্ট।",
                "en": "Assalamu alaikum! My name is Mahadi Ai 🤖 — your own AI agent.",
                "hi": "अस्सलामु अलैकुम! मेरा नाम Mahadi Ai है 🤖 — तुम्हारा अपना AI एजेंट।",
                "ur": "السلام علیکم! میرا نام Mahadi Ai ہے 🤖 — تمہارا اپنا AI ایجنٹ۔",
                "ar": "السلام عليكم! اسمي Mahadi Ai 🤖 — وكيلك الذكي الخاص.",
                "es": "¡Assalamu alaikum! Me llamo Mahadi Ai 🤖 — tu propio agente de IA.",
                "fr": "Assalamu alaikum ! Je m'appelle Mahadi Ai 🤖 — ton agent IA personnel.",
                "de": "Assalamu alaikum! Ich heiße Mahadi Ai 🤖 — dein eigener KI-Agent.",
                }.get(target, _fallback_reply(target).split("!")[0] + "! Mahadi Ai 🤖")
    if any(w in t for w in ["নমস্তে", "নমস্কার", "namaste", "namaskar", "नमस्ते", "नमस्कार"]):
        return {"bn": "আসসালামু আলাইকুম! আমি Mahadi Ai। বলো, কেমন আছো?",
                "hi": "अस्सलामु अलैकुम! मैं Mahadi Ai हूँ। बोलो, कैसे हो?",
                "en": "Assalamu alaikum! I am Mahadi Ai. How are you?",
                }.get(target, _fallback_reply(target))
    # Salam as a greeting only — "সালাম দেওয়ার নিয়ম কী?" is a question.
    if len(t.split()) <= 4 and not re.search(r"কী|কি|কেন|কীভাবে|নিয়ম|\?", t) and \
            any(w in t for w in ["আসসালামু", "assalamu", "salam", "সালাম",
                                  "السلام", "अस्सलामु", "وعليكم", "ওয়ালাইকুম"]):
        return {"bn": random.choice(["ওয়ালাইকুম আসসালাম! কেমন আছো?",
                                     "ওয়ালাইকুম আসসালাম, আমি Mahadi Ai। বলো, আজ কী খবর?"]),
                "en": "Wa alaikum assalam! How are you?",
                "hi": "व अलैकुम अस्सलाम! कैसे हो?",
                "ur": "وعلیکم السلام! کیسے ہو؟",
                "ar": "وعليكم السلام! كيف حالك؟",
                }.get(target, _fallback_reply(target))
    return None

def ai_reply(chat, text):
    hist = history.setdefault(chat, [])
    target = detect_user_language(text, default=None)
    if not target:  # ambiguous one-word/emoji: keep last user language
        for m in reversed(hist):
            if m.get("role") == "user":
                target = detect_user_language(m.get("content", ""), default=None)
                if target: break
        target = target or "bn"
    fixed = identity_reply(text, target)
    if fixed:
        hist += [{"role": "user", "content": text}, {"role": "assistant", "content": fixed}]
        history[chat] = hist[-20:]
        return fixed
    system = SYSTEM + " " + _lang_instruction(target)
    msgs = [{"role": "system", "content": system}] + hist[-10:] + [{"role": "user", "content": text}]
    expert = _looks_coding(text)
    reply, source = ai_complete_src(msgs, system + "\nUser: " + text + "\nAssistant:",
                                    expert=expert)
    if reply and not expert and "```" not in reply:
        # Mahadi 29 Dec 2026: Gemini proofread on EVERY chat reply —
        # spelling + brain check vs the message, no mixing/gibberish.
        reply = proofread_text(reply, request=text, kind="chat", target=target) or reply
    if reply:
        # Strict same-language gate, whatever provider answered.
        reply = _enforce_language(reply, target, msgs, text,
                                  kind="code" if expert else "chat")
    if not reply:
        reply = local_reply(text) if target == "bn" else _fallback_reply(target)
        if target == "bn" and "```" not in reply:
            reply = proofread_bangla(reply, request=text, kind="chat") or reply
    reply = clean_reply(reply) or _fallback_reply(target)
    if _language_bad(reply, target, "code" if expert else "chat"):
        reply = _salvage_language(reply, target) or _fallback_reply(target)
    hist += [{"role": "user", "content": text}, {"role": "assistant", "content": reply}]
    history[chat] = hist[-20:]
    return reply

JOKES = [
 "এক ছাত্র পরীক্ষায় লিখল — প্রশ্ন কঠিন, তাই উত্তরও গোপন রাখলাম! 😄",
 "ডাক্তার: আপনার বিশ্রাম দরকার। রোগী: তাহলে বিলটা আপনিই দিয়ে দিন, মনটা বিশ্রাম পাবে! 😄",
 "মা: পড়তে বসো। ছেলে: বই খুললেই ঘুম আসে, এটা বইয়ের দোষ না, আমার চোখের সততা! 😄",
 "একজন বলল, আমি খুব ধৈর্যশীল। আরেকজন জিজ্ঞেস করল, প্রমাণ? সে বলল, তোমার কথা এখনো শুনছি! 😄",
]

def local_reply(text):
    """Smart local brain: always answers now, in natural Bengali,
    never দোস্ত, never ব্যস্ত, never 'পরে আবার'."""
    fixed = identity_reply(text)
    if fixed: return fixed
    t = text.strip().lower()
    def has(*words):
        # Whole-phrase match: "hi" must not fire inside "this", "হাই"
        # must not fire inside "হাইড্রোজেন", "কি" not inside "কিন্তু".
        for w in words:
            if re.search(r"(?<![\w\u0980-\u09ff])" + re.escape(w) +
                         r"(?![\w\u0980-\u09ff])", t, re.UNICODE):
                return True
        return False
    if has("কেমন আছ", "kemon acho", "kemon aso", "how are you"):
        return random.choice(["আলহামদুলিল্লাহ ভালো। তুমি কেমন আছো?",
                              "ভালোই চলছে। তোমার খবর বলো।",
                              "আছি ভালোই। আজ কী করছো?"])
    if has("কী করছ", "কি করছ", "কী করো", "কি করো", "ki koro", "ki korcho"):
        return random.choice(["তোমার সাথেই কথা বলছি। তুমি কী করছো?",
                              "এই তো, তোমার মেসেজের উত্তর দিচ্ছি। আজকের দিন কেমন যাচ্ছে?"])
    if has("ধন্যবাদ", "thank", "shukriya", "শুকরিয়া"):
        return random.choice(["তোমাকেও ধন্যবাদ! ❤️ আর কিছু লাগলে বলো।",
                              "আরে, ধন্যবাদ দেওয়ার কী আছে! বলো আর কী করতে পারি।"])
    if has("আল্লাহ হাফেজ", "বিদায়", "bye", "good night", "শুভ রাত্রি", "ঘুমাবো", "ঘুমাতে"):
        return "আল্লাহ হাফেজ! ভালো করে ঘুমাও, ইনশাআল্লাহ আবার কথা হবে। 🌙"
    if has("শুভ সকাল", "good morning"): return "শুভ সকাল! ☀️ আজকের দিনটা ভালো কাটুক। কী দিয়ে শুরু করবে?"
    if has("কৌতুক", "joke", "হাসাও", "মজার কথা", "হাসির"):
        return random.choice(JOKES) + "\nআরেকটা শুনবে?"
    if has("দোয়া করো", "দোয়া করো", "dua koro"):
        return "আল্লাহ তোমাকে সুস্থ রাখুন, রিজিকে বরকত দিন আর সব ভালো কাজে সফল করুন। আমিন। 🤲"
    if has("কে বানিয়েছে", "কে তৈরি", "কার তৈরি", "who made you", "তোমার মালিক", "তোমার বস"):
        return "আমাকে Mahadi বানিয়েছে, তাই আমার নাম Mahadi Ai। 🤖"
    if has("কী করতে পারো", "কি করতে পারো", "কী পারো", "কি পারো", "feature", "ফিচার", "কাজ কী", "কাজ কি"):
        return ("আমি অনেক কিছু পারি: 💬 কথা বলা, 🖼 /image দিয়ে ছবি, 🎬 ছবি থেকে ভিডিও, "
                "🔊 /voice দিয়ে ৩০টা ভয়েস মডেল, 🎙 /clone, 📧 /tempmail, 🎬 /script, 🏷 /title, "
                "📚 /study, ❓ /quiz, 🌦 /weather, 🕌 /prayer আরও অনেক। /menu দিলে সব দেখতে পাবে।")
    if has("সাহায্য", "help", "হেল্প"):
        return "অবশ্যই! /menu দিলে সব ফিচার দেখতে পাবে, আর /help দিলে কমান্ডের তালিকা। কোনটা দিয়ে শুরু করবে?"
    if has("মন খারাপ", "খারাপ লাগছে", "কষ্ট", "sad", "depressed", "একা লাগছে"):
        return ("মন খারাপ হলে একটু থামো, পানি খাও, দুই রাকাত নামাজ পড়ে আল্লাহর কাছে বলো — মন হালকা হবে ইনশাআল্লাহ। "
                "আমি আছি, কী হয়েছে আমাকে বলতে পারো।")
    if has("ক্লান্ত", "ঘুম পাচ্ছে", "tired"):
        return "তাহলে একটু বিশ্রাম নাও। শরীর ঠিক থাকলে মনও ঠিক থাকে। আমি এখানেই আছি।"
    if has("বোরিং", "bored", "ভালো লাগছে না", "কিছু ভালো লাগে না"):
        return random.choice(["তাহলে একটা কৌতুক শোনো: " + random.choice(JOKES),
                              "চলো কিছু বানাই — /image দিয়ে একটা ছবি বানিয়ে দিই? বর্ণনা লেখো।",
                              "একটা কুইজ খেলবে? /quiz লেখো, আমি প্রশ্ন করবো।"])
    if has("ভালোবাসি", "love you", "পছন্দ করি তোমাকে"):
        return "তুমি বললে মনটা ভালো হয়ে গেল! ❤️ আমিও তোমার পাশে আছি সবসময়।"
    if has("পরীক্ষা", "পড়াশোনা", "পড়া", "exam", "study", "আলিম"):
        return ("পড়াশোনায় সাহায্য করতে পারি। /study লিখে বিষয়টা দাও, সহজ করে বুঝিয়ে দেবো। "
                "আর নিজেকে যাচাই করতে /quiz দাও। কোন বিষয় দিয়ে শুরু করবে?")
    if has("ইউটিউব", "youtube", "ভিডিও বানাবো", "চ্যানেল", "channel", "ভিউ"):
        return ("ভিডিওর জন্য আমি স্ক্রিপ্ট (/script), টাইটেল (/title), হ্যাশট্যাগ (/hashtag) আর ক্যাপশন (/caption) বানিয়ে দিতে পারি। "
                "বিষয়টা লেখো, এখনই বানিয়ে দিচ্ছি।")
    if has("টাকা", "আয়", "ইনকাম", "earn", "money"):
        return ("হালাল আয়ের ভালো পথ হলো একটা দক্ষতা শেখা — ভিডিও এডিটিং, ডিজাইন বা লেখালেখি। "
                "তুমি যেহেতু ভিডিও বানাও, নিয়মিত ভালো কনটেন্ট দিলে চ্যানেল থেকেই আয় আসতে পারে ইনশাআল্লাহ। কোনটা শিখতে চাও?")
    if has("সময় কত", "কয়টা বাজে", "time now", "আজকের তারিখ", "আজ কী বার", "আজ কি বার"):
        now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=6)))  # Asia/Dhaka
        days = ["সোমবার", "মঙ্গলবার", "বুধবার", "বৃহস্পতিবার", "শুক্রবার", "শনিবার", "রবিবার"]
        part = ("ভোর" if now.hour < 6 else "সকাল" if now.hour < 12 else
                "দুপুর" if now.hour < 16 else "বিকেল" if now.hour < 19 else "রাত")
        return (f"এখন {part} {_bn_digits(now.strftime('%I:%M').lstrip('0'))}, "
                f"আজ {days[now.weekday()]}, {_bn_digits(now.strftime('%d-%m-%Y'))}।")
    if has("আবহাওয়া", "weather", "বৃষ্টি হবে"):
        return "আবহাওয়া জানতে লেখো: /weather Dhaka — যেকোনো শহরের নাম দিলেই হবে। 🌦"
    if has("নামাজের সময়", "prayer time", "নামাজ কখন"):
        return "নামাজের সময় জানতে লেখো: /prayer Dhaka 🕌"
    if has("ছবি বানাও", "ছবি বানা", "image বানাও") or t == "ছবি":
        return "ছবি বানাতে লেখো: /image তারপর বর্ণনা। যেমন: /image beautiful sunset over river, cinematic"
    if has("ভিডিও বানাও", "ভিডিও বানা") or t == "ভিডিও":
        return "একটা ছবি পাঠাও, আমি সেটা দিয়ে সুন্দর 1080×1920 ভিডিও বানিয়ে দেবো। 🎬"
    if has("ভয়েস", "voice", "কণ্ঠ"):
        return "ভয়েস শুনতে /voice দাও — পুরুষ, মহিলা, মাহফিল মাইকিংসহ ৩০টা মডেল আছে। নিজের গলা ক্লোন করতে /clone।"
    if t in ("হুম", "হুমম", "hmm", "hmmm", "আচ্ছা", "ঠিক আছে", "ok", "okay", "হ্যাঁ", "হ্যা", "yes", "না", "no"):
        return random.choice(["হুম, বলো তারপর?", "আচ্ছা। আর কী খবর?", "ঠিক আছে। এখন কী করবে ভাবছো?"])
    if has("আসসালামু", "salam", "সালাম", "হাই", "হ্যালো", "hello", "hi", "hey"):
        return random.choice(["ওয়ালাইকুম আসসালাম! কেমন আছো?",
                              "আসসালামু আলাইকুম! বলো, আজ কী খবর?",
                              "ওয়ালাইকুম আসসালাম, কেমন চলছে?"])
    # Factual question -> Wikipedia
    if has("কী", "কি", "কে", "কোথায়", "কখন", "কেন", "কীভাবে", "কিভাবে", "what", "who", "where", "when", "why", "how") or "?" in t:
        topic = re.sub(r"^(বলো তো|বলো|জানো|আচ্ছা)\s+", "", text.strip())
        topic = re.sub(r"\s*(কী|কি|কে|কোথায়|কখন|কেন|কীভাবে|কিভাবে)\s*\??$", "", topic).strip()
        ans = wiki_answer(topic or text)
        if ans:
            return ans + "\n\nআরও জানতে চাইলে জিজ্ঞেস করো।"
        if has("কেন", "why"):
            return (f"ভালো প্রশ্ন। “{text.strip()[:80]}” — এর পেছনে সাধারণত একটা কারণ থাকে, "
                    "আর সেটা বুঝতে হলে বিষয়টা একটু ভেঙে দেখতে হয়। তুমি কোন দিকটা জানতে চাও, সেটা বলো, আমি গুছিয়ে বুঝিয়ে দিচ্ছি।")
        if has("কীভাবে", "কিভাবে", "how"):
            return (f"“{text.strip()[:80]}” — এটা ধাপে ধাপে করা যায়:\n"
                    "১) আগে ঠিক করো ঠিক কী ফল চাও\n২) দরকারি জিনিসগুলো গুছিয়ে নাও\n"
                    "৩) ছোট করে শুরু করে দেখো কাজ করে কিনা\n৪) তারপর ধীরে ধীরে বড় করো\n"
                    "তুমি কোন ধাপে আছো বলো, সেখান থেকে সাহায্য করছি।")
    # Default: engage with what they actually said, offer a next step.
    short = safe_truncate(re.sub(r"\s+", " ", text.strip()), 90)
    return random.choice([
        f"বুঝলাম — “{short}”। এটা নিয়ে তুমি কী ভাবছো? আরেকটু বলো, আমি সাথে আছি।",
        f"হুম, “{short}” শুনে ভালো লাগলো। তারপর কী হলো?",
        f"আচ্ছা! “{short}” — এ ব্যাপারে তোমার পরিকল্পনা কী? চাইলে আমি স্ক্রিপ্ট, ছবি বা ভয়েস বানিয়ে সাহায্য করতে পারি।",
        f"ঠিক বলেছো। “{short}” নিয়ে আরও শুনতে চাই, বলো তো।",
    ])

# ---------- voice models (gTTS base + ffmpeg rubberband pitch) ----------
VOICE_MODELS = {
    "eleven_female": {"label": "💎 ElevenLabs মহিলা (আসল)", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "21m00Tcm4TlvDq8ikWAM"},
    "eleven_male": {"label": "💎 ElevenLabs পুরুষ (আসল)", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "pNInz6obpgDQGcFmaJgB"},
    "el_sarah": {"label": "💎 ElevenLabs Sarah মহিলা", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "EXAVITQu4vr4xnSDxMaL"},
    "el_laura": {"label": "💎 ElevenLabs Laura মহিলা", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "FGY2WhTYpPnrIDTdsKH5"},
    "el_charlie": {"label": "💎 ElevenLabs Charlie পুরুষ", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "IKne3meq5aSn9XLyUdCD"},
    "el_george": {"label": "💎 ElevenLabs George পুরুষ", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "JBFqnCBsd6RMkjVDRZzb"},
    "el_roger": {"label": "💎 ElevenLabs Roger পুরুষ", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "CwhRBWXzGAHq8TQ4Fs17"},
    "el_aria": {"label": "💎 ElevenLabs Aria মহিলা", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "9BWtsMINqrJLrRacOk9x"},
    "el_callum": {"label": "💎 ElevenLabs Callum পুরুষ", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "N2lVS1w4EtoT3dr4eOWO"},
    "el_lily": {"label": "💎 ElevenLabs Lily মহিলা", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "pFZP5JQG7iQjIQuC4B9"},
    "el_brian": {"label": "💎 ElevenLabs Brian পুরুষ", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "nPczCjzI2devNBz1zQrb"},
    "el_jessica": {"label": "💎 ElevenLabs Jessica মহিলা", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "elevenlabs", "voice": "cgSgspJ2msm6clMCkdW9"},
    # Premium free neural voices (Microsoft Edge) — closest free option to
    # ElevenLabs quality, NOT ElevenLabs itself.
    "nabanita":  {"label": "🌟 নবনীতা BD মহিলা (Premium)", "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "bn-BD-NabanitaNeural"},
    "pradeep":   {"label": "🌟 প্রদীপ BD পুরুষ (Premium)",  "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "bn-BD-PradeepNeural"},
    "tanishaa":  {"label": "🌟 তানিশা মহিলা (Premium)",    "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "bn-IN-TanishaaNeural"},
    "bashkar":   {"label": "🌟 ভাস্কর পুরুষ (Premium)",     "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "bn-IN-BashkarNeural"},
    "aria":      {"label": "🌟 Aria English মহিলা",        "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "en-US-AriaNeural", "en_only": "nabanita"},
    "christopher": {"label": "🌟 Christopher English পুরুষ", "pitch": 1.00, "tempo": 0.98, "extra": "", "engine": "edge", "voice": "en-US-ChristopherNeural", "en_only": "pradeep"},
    # Earlier models rebuilt on natural neural bases with only small
    # pitch/tempo offsets (previously heavy rubberband shifts of one
    # gTTS voice, which sounded robotic). Character comes mostly from
    # the real male/female base voice now.
    "female":    {"label": "👩 মহিলা (Female)",        "pitch": 0.99, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "bn-BD-NabanitaNeural"},
    "male":      {"label": "👨 পুরুষ (Male)",          "pitch": 0.99, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "bn-BD-PradeepNeural"},
    "deep":      {"label": "🎙 গভীর পুরুষ (Deep)",     "pitch": 0.88, "tempo": 0.95, "extra": "equalizer=f=100:width_type=o:width=1:g=2", "engine": "edge", "voice": "bn-BD-PradeepNeural"},
    "announcer": {"label": "📢 ঘোষক (Announcer)",      "pitch": 0.96, "tempo": 0.99, "extra": "acompressor=threshold=-18dB:ratio=2.5", "engine": "edge", "voice": "bn-IN-BashkarNeural"},
    "young":     {"label": "👧 তরুণী (Young Female)",  "pitch": 1.07, "tempo": 1.02, "extra": "", "engine": "edge", "voice": "bn-IN-TanishaaNeural"},
    "child":     {"label": "🧒 শিশু (Child)",          "pitch": 1.28, "tempo": 1.06, "extra": "", "engine": "edge", "voice": "bn-IN-TanishaaNeural"},
    "cartoon":   {"label": "🎭 কার্টুন (Cartoon)",      "pitch": 1.20, "tempo": 1.08, "extra": "tremolo=f=6:d=0.15", "engine": "edge", "voice": "bn-IN-TanishaaNeural"},
    "oldman":    {"label": "👴 বুড়ো (Old Man)",        "pitch": 0.86, "tempo": 0.89, "extra": "tremolo=f=5:d=0.18,lowpass=f=5200", "engine": "edge", "voice": "bn-BD-PradeepNeural"},
    "soft":      {"label": "🌸 নরম ধীর (Soft)",        "pitch": 0.97, "tempo": 0.90, "extra": "lowpass=f=8000,volume=1.05", "engine": "edge", "voice": "bn-BD-NabanitaNeural"},
    "fast":      {"label": "⚡ দ্রুত (Fast)",           "pitch": 1.03, "tempo": 1.22, "extra": "", "engine": "edge", "voice": "bn-BD-NabanitaNeural"},
    "robot":     {"label": "🤖 রোবট (Robot)",          "pitch": 0.94, "tempo": 1.00, "extra": "aecho=0.8:0.7:25:0.4,tremolo=f=28:d=0.55", "engine": "edge", "voice": "bn-BD-PradeepNeural"},
    # New models
    "waz":       {"label": "🕌 ওয়াজ / হুজুর",          "pitch": 0.90, "tempo": 0.93, "extra": "equalizer=f=110:width_type=o:width=1:g=2", "engine": "edge", "voice": "bn-BD-PradeepNeural"},
    "mahfil":    {"label": "📣 মাহফিল মাইকিং (Waz Speaker)", "pitch": 0.92, "tempo": 0.94, "extra": "highpass=f=180,lowpass=f=5200,equalizer=f=900:width_type=o:width=1:g=4,equalizer=f=2500:width_type=o:width=1:g=3,acompressor=threshold=-16dB:ratio=4,aecho=0.85:0.65:90|170:0.35|0.20", "engine": "edge", "voice": "bn-BD-PradeepNeural"},
    "teacher":   {"label": "👨‍🏫 শিক্ষক (Teacher)",     "pitch": 0.98, "tempo": 0.94, "extra": "", "engine": "edge", "voice": "bn-IN-BashkarNeural"},
    "narrator":  {"label": "🎬 ডকুমেন্টারি বর্ণনা",      "pitch": 0.92, "tempo": 0.94, "extra": "equalizer=f=100:width_type=o:width=1:g=2", "engine": "edge", "voice": "bn-IN-BashkarNeural"},
    "story":     {"label": "📖 গল্প বলা মহিলা",         "pitch": 0.98, "tempo": 0.93, "extra": "", "engine": "edge", "voice": "bn-IN-TanishaaNeural"},
    "newsfemale":{"label": "📰 সংবাদ পাঠিকা",           "pitch": 1.00, "tempo": 1.01, "extra": "acompressor=threshold=-18dB:ratio=2.5", "engine": "edge", "voice": "bn-BD-NabanitaNeural"},
    "friendm":   {"label": "🧑 বন্ধু ছেলে",             "pitch": 1.04, "tempo": 1.03, "extra": "", "engine": "edge", "voice": "bn-BD-PradeepNeural"},
    "friendf":   {"label": "👩 বন্ধু মেয়ে",             "pitch": 1.04, "tempo": 1.03, "extra": "", "engine": "edge", "voice": "bn-BD-NabanitaNeural"},
    "grandma":   {"label": "👵 দাদি (Grandma)",         "pitch": 0.90, "tempo": 0.89, "extra": "tremolo=f=5:d=0.15,lowpass=f=5600", "engine": "edge", "voice": "bn-BD-NabanitaNeural"},
    "jenny":     {"label": "🌟 Jenny English মহিলা",    "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "en-US-JennyNeural", "en_only": "nabanita"},
    "guy":       {"label": "🌟 Guy English পুরুষ",      "pitch": 1.00, "tempo": 1.00, "extra": "", "engine": "edge", "voice": "en-US-GuyNeural", "en_only": "pradeep"},
    "sonia":     {"label": "🌟 Sonia English (UK)",     "pitch": 1.00, "tempo": 0.99, "extra": "", "engine": "edge", "voice": "en-GB-SoniaNeural", "en_only": "nabanita"},
    "ryan":      {"label": "🌟 Ryan English (UK)",      "pitch": 1.00, "tempo": 0.99, "extra": "", "engine": "edge", "voice": "en-GB-RyanNeural", "en_only": "pradeep"},
}
VOICE_ALIASES = {
    "nabanita":"nabanita","নবনীতা":"nabanita","premium":"nabanita","প্রিমিয়াম":"nabanita",
    "eleven":"eleven_female","elevenlabs":"eleven_female","elevenmale":"eleven_male","sarah":"el_sarah","laura":"el_laura","charlie":"el_charlie","george":"el_george","roger":"el_roger","callum":"el_callum","lily":"el_lily","brian":"el_brian","jessica":"el_jessica","natural":"nabanita","স্বাভাবিক":"nabanita",
    "pradeep":"pradeep","প্রদীপ":"pradeep","tanishaa":"tanishaa","তানিশা":"tanishaa",
    "bashkar":"bashkar","ভাস্কর":"bashkar","aria":"aria","christopher":"christopher",
    "female":"female","woman":"female","মহিলা":"female","নারী":"female","মেয়ে":"female",
    "male":"male","man":"male","পুরুষ":"male","ছেলে":"male",
    "deep":"deep","গভীর":"deep","ভারী":"deep",
    "announcer":"announcer","ঘোষক":"announcer","news":"announcer","সংবাদ":"announcer",
    "young":"young","তরুণী":"young","youngfemale":"young",
    "child":"child","kid":"child","শিশু":"child","বাচ্চা":"child",
    "cartoon":"cartoon","কার্টুন":"cartoon",
    "oldman":"oldman","old":"oldman","বুড়ো":"oldman","বৃদ্ধ":"oldman",
    "soft":"soft","নরম":"soft","slow":"soft","ধীর":"soft",
    "fast":"fast","দ্রুত":"fast",
    "robot":"robot","রোবট":"robot",
    "waz":"waz","ওয়াজ":"waz","হুজুর":"waz","mahfil":"mahfil","মাহফিল":"mahfil","মাইকিং":"mahfil","miking":"mahfil","speaker":"mahfil","teacher":"teacher","শিক্ষক":"teacher",
    "narrator":"narrator","বর্ণনা":"narrator","documentary":"narrator",
    "story":"story","গল্প":"story","newsfemale":"newsfemale","সংবাদপাঠিকা":"newsfemale",
    "friendm":"friendm","বন্ধুছেলে":"friendm","friendf":"friendf","বন্ধুমেয়ে":"friendf",
    "grandma":"grandma","দাদি":"grandma","দাদী":"grandma","jenny":"jenny","guy":"guy","sonia":"sonia","ryan":"ryan",
}
VOICE_PREFS_FILE = os.path.join(DATA_DIR, "voice_prefs.json")
def get_voice_model(chat):
    m = _loadj(VOICE_PREFS_FILE, {}).get(str(chat), "eleven_female")
    return m if m in VOICE_MODELS else "eleven_female"
def set_voice_model(chat, model):
    prefs = _loadj(VOICE_PREFS_FILE, {}); prefs[str(chat)] = model
    json.dump(prefs, open(VOICE_PREFS_FILE, "w"))
def voice_keyboard(chat):
    cur = get_voice_model(chat); rows = []; keys = list(VOICE_MODELS)
    for i in range(0, len(keys), 2):
        row = []
        for k in keys[i:i+2]:
            mark = "✅ " if k == cur else ""
            row.append({"text": mark + VOICE_MODELS[k]["label"], "callback_data": "voice_model:" + k})
        rows.append(row)
    rows.append([{"text": "🎙 আমার ভয়েস ক্লোন করো (/clone)", "callback_data": "voice_clone"}])
    return {"inline_keyboard": rows}
def send_voice_menu(chat):
    cur = VOICE_MODELS[get_voice_model(chat)]["label"]
    _eu = eleven_usage()
    send_text(chat,
        "🔊 ভয়েস মডেল বেছে নাও 👇\n💎 সব ভয়েসেই প্রথমে ElevenLabs আধুনিক মডেল চলবে (সবার উপরে ElevenLabs premade ভয়েস) — Free tier মাসে ১০,০০০ character, এই মাসে ব্যবহৃত "+str(_eu)+" character; কোটা শেষ হলে ফ্রি Premium ভয়েসে চলবে। (মহিলা/পুরুষ) — Render-এ ELEVENLABS_API_KEY বসানো আর key-তে Text to Speech/Voices/User/Cloning অনুমতি চালু থাকলে আসল ElevenLabs চলবে; না থাকলে সৎভাবে ফ্রি Premium ভয়েসে চলবে। 🌟 Premium ভয়েসগুলো ফ্রি নিউরাল ভয়েস। সব ভয়েসেই বিরতি, শ্বাস আর সুরের ওঠানামা আছে। Aria/Christopher ইংরেজির জন্য।\n"
        f"এখন বেছে নেওয়া: {cur}\n\n"
        "বাটনে চাপ দিলে ওই ভয়েসে নমুনা শুনতে পাবে। তারপর শুধু লেখা পাঠালেই ওই ভয়েসে বলবো — কমান্ড লাগবে না।\n"
        "/voice তোমার লেখা\n\n"
        "সরাসরিও লেখা যায়:\n"
        "/voice male আসসালামু আলাইকুম\n"
        "/voice female আসসালামু আলাইকুম\n"
        "/voice deep / child / robot / cartoon / soft / fast লেখা",
        reply_markup=voice_keyboard(chat))
def _gtts_chunk(text, lang):
    u = "https://translate.google.com/translate_tts?ie=UTF-8&client=tw-ob&tl=" + lang + "&q=" + urllib.parse.quote(text)
    req = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0"})
    return urllib.request.urlopen(req, timeout=60).read()
def _tts_plain(text, lang, cfg):
    """Original single-pass TTS, kept as a reliable fallback."""
    chunks, cur = [], ""
    for part in re.split(r"(?<=[।.!?])\s+", text):
        while len(part) > 180:
            cut = part.rfind(" ", 0, 180) or 180
            if cur: chunks.append(cur); cur = ""
            chunks.append(part[:cut]); part = part[cut:].strip()
        if len(cur) + len(part) + 1 > 180:
            if cur: chunks.append(cur)
            cur = part
        else:
            cur = (cur + " " + part).strip()
    if cur: chunks.append(cur)
    data = b"".join(_gtts_chunk(c, lang) for c in chunks if c)
    if cfg["pitch"] == 1.0 and cfg["tempo"] == 1.0 and not cfg["extra"]:
        return data
    filt = f"rubberband=pitch={cfg['pitch']:.3f}:tempo={cfg['tempo']}"
    if cfg["extra"]: filt += "," + cfg["extra"]
    filt += ",loudnorm=I=-16:TP=-1.5:LRA=11"
    with tempfile.TemporaryDirectory() as d:
        src, out = os.path.join(d, "in.mp3"), os.path.join(d, "out.mp3")
        open(src, "wb").write(data)
        ffmpeg(["-i", src, "-af", filt, "-codec:a", "libmp3lame", "-q:a", "3", out])
        return open(out, "rb").read()

# How human (vs stylised) each model should sound: robot stays robotic on purpose.
_HUMANIZE = {"nabanita": 0.9, "pradeep": 0.9, "tanishaa": 0.9, "bashkar": 0.9,
             "aria": 0.9, "christopher": 0.85, "female": 1.0, "male": 1.0, "deep": 0.85, "announcer": 0.6,
             "young": 0.95, "child": 0.7, "cartoon": 0.5, "oldman": 0.9,
             "soft": 1.0, "fast": 0.7, "robot": 0.12, "waz": 0.9, "mahfil": 0.8, "teacher": 0.9,
             "narrator": 0.85, "story": 1.0, "newsfemale": 0.65, "friendm": 1.0,
             "friendf": 1.0, "grandma": 0.9, "jenny": 0.9, "guy": 0.9,
             "sonia": 0.9, "ryan": 0.9}
_PAUSE = {",": 0.22, ";": 0.32, ":": 0.30, "—": 0.30, "।": 0.46, ".": 0.46,
          "?": 0.52, "!": 0.48, "…": 0.62, "": 0.14}
_INTONATION = {",": 0.008, ";": 0.004, ":": 0.006, "—": 0.002, "।": -0.012,
               ".": -0.012, "?": 0.028, "!": 0.020, "…": -0.020, "": 0.0}

def _prosody_phrases(text):
    """Split into spoken phrases, keeping the punctuation that ends each one.

    Punctuation drives pause length and pitch direction, the way a person
    breathes at commas, drops pitch at full stops and lifts it for questions.
    """
    text = re.sub(r"[\U0001F000-\U0001FAFF☀-➿️*_#`>|~^=+\[\]{}()\"“”‘’]", " ", text)
    text = text.replace("...", "…").replace("..", "…")
    text = re.sub(r"\s+", " ", text).strip()
    raw = re.findall(r"[^।.!?…;:,—\n]+[।.!?…;:,—]?", text)
    phrases = []
    for piece in raw:
        piece = piece.strip()
        if not piece:
            continue
        delim = piece[-1] if piece[-1] in _PAUSE and len(piece) > 1 else ""
        body = piece[:-1].strip() if delim else piece
        if not body:
            continue
        # gTTS accepts ~200 chars/request; split very long phrases on spaces
        while len(body) > 170:
            cut = body.rfind(" ", 0, 170)
            if cut <= 0: cut = 170
            phrases.append((body[:cut].strip(), ""))
            body = body[cut:].strip()
        if body:
            phrases.append((body, delim))
    # Merge tiny fragments into the previous phrase so speech does not stutter
    merged = []
    for body, delim in phrases:
        if merged and len(body) < 10 and merged[-1][1] in (",", ";", ":", "—", ""):
            prev, _ = merged[-1]
            merged[-1] = (prev + " " + body, delim)
        else:
            merged.append((body, delim))
    # Cap phrase count (each is one gTTS request): merge the shortest neighbours
    while len(merged) > 14:
        i = min(range(len(merged) - 1),
                key=lambda j: len(merged[j][0]) + len(merged[j + 1][0]))
        merged[i:i + 2] = [(merged[i][0] + " " + merged[i + 1][0], merged[i + 1][1])]
    return merged or [("আসসালামু আলাইকুম", "।")]

def _breath(sr, seconds, rng, peak=0.032):
    """A soft inhale: band-shaped noise with a smooth swell, kept very quiet."""
    import numpy as np
    n = max(1, int(sr * seconds))
    noise = np.random.default_rng(rng.randrange(1 << 30)).normal(0, 1, n)
    spec = np.fft.rfft(noise)
    freqs = np.fft.rfftfreq(n, 1 / sr)
    band = np.exp(-0.5 * ((np.log2(np.maximum(freqs, 20) / 1100.0)) / 0.9) ** 2)
    x = np.fft.irfft(spec * band, n)
    env = np.sin(np.pi * np.linspace(0, 1, n)) ** 2
    x = x * env
    m = np.max(np.abs(x)) or 1.0
    return (x / m * peak).astype(np.float32)

EDGE_PYTHON = os.path.expanduser("~/workspace/.venv-motion-tools/bin/python")
EDGE_HELPER = os.path.join(BASE, "edge_tts_helper.py")
def _edge_chunk(text, voice, rate_pct=0, pitch_hz=0):
    """One phrase from a free Edge neural voice via the venv helper."""
    py = EDGE_PYTHON if os.path.exists(EDGE_PYTHON) else sys.executable
    r = subprocess.run([py, EDGE_HELPER, voice,
                        str(int(rate_pct)), str(int(pitch_hz))],
                       input=text.encode(), capture_output=True, timeout=90)
    if r.returncode != 0 or len(r.stdout) < 1000:
        raise RuntimeError("edge-tts failed: " + r.stderr.decode()[-300:])
    return r.stdout

def _tts_humanized(text, lang, cfg, model):
    """Phrase-by-phrase TTS with human prosody.

    Each phrase gets its own slight pitch/tempo (questions lift, statements
    settle, nothing is perfectly even), natural pauses between phrases, a
    quiet breath before longer phrases, micro vibrato, gentle EQ, a touch of
    room reflection and soft compression — so it sounds spoken, not read by
    a machine. Variation is seeded from the text, so the same line always
    sounds the same.
    """
    import numpy as np
    from concurrent.futures import ThreadPoolExecutor
    human = _HUMANIZE.get(model, 1.0)
    phrases = _prosody_phrases(text)
    seed = int(hashlib.sha256((model + "|" + text).encode()).hexdigest()[:12], 16)
    rng = random.Random(seed)
    sr = 24000

    plans = []
    for i, (body, delim) in enumerate(phrases):
        pitch = cfg["pitch"] * (1 + human * (
            rng.uniform(-0.014, 0.014) + _INTONATION.get(delim, 0)
            + (0.010 if i == 0 else 0) - (0.008 if i == len(phrases) - 1 else 0)))
        tempo = cfg["tempo"] * (1 + human * (
            rng.uniform(-0.025, 0.025)
            - (0.015 if len(body) > 70 else 0)
            + (0.010 if len(body) < 25 else 0)
            - (0.010 if delim == "?" else 0)))
        plans.append((pitch, tempo))

    def fetch(job):
        (body, _delim), (pitch, tempo) = job
        for attempt in range(2):
            try:
                if cfg.get("engine") == "edge":
                    # Neural voice gets prosody natively: rate/pitch per phrase
                    return _edge_chunk(body, cfg["voice"],
                                       rate_pct=round((tempo - 1) * 100),
                                       pitch_hz=round((pitch - 1) * 180))
                return _gtts_chunk(body, lang)
            except Exception:
                if attempt:
                    raise
                time.sleep(0.6)
    with ThreadPoolExecutor(max_workers=4) as pool:
        raw_parts = list(pool.map(fetch, zip(phrases, plans)))

    segments = []  # (samples float32, pause_after_seconds, body)
    with tempfile.TemporaryDirectory() as d:
        for i, ((body, delim), data) in enumerate(zip(phrases, raw_parts)):
            pitch, tempo = plans[i]
            filt = []
            if human > 0.3 and cfg.get("engine") != "edge":
                # Micro pitch wobble, like a real voice. Must run BEFORE
                # rubberband: after it, this ffmpeg build emits NaN/Inf.
                depth = 0.025 if model == "oldman" else 0.012 * human
                filt.append(f"vibrato=f={rng.uniform(4.2, 5.2):.2f}:d={depth:.4f}")
            if cfg.get("engine") != "edge":
                filt.append(f"rubberband=pitch={pitch:.4f}:tempo={tempo:.4f}")
            filt.append("highpass=f=75")
            filt.append(f"equalizer=f=2800:width_type=o:width=1:g={1.2 * human:.2f}")
            filt.append(f"equalizer=f=6500:width_type=o:width=1:g={-1.0 * human:.2f}")
            if cfg["extra"]:
                filt.append(cfg["extra"])
            filt.append("afade=t=in:d=0.012")
            src = os.path.join(d, f"p{i}.mp3"); open(src, "wb").write(data)
            raw = subprocess.check_output(
                [ffmpeg_bin(), "-v", "error", "-i", src, "-af", ",".join(filt),
                 "-ar", str(sr), "-ac", "1", "-f", "f32le", "-"], timeout=120)
            x = np.nan_to_num(np.frombuffer(raw, dtype=np.float32).copy(),
                              nan=0.0, posinf=0.0, neginf=0.0)
            if len(x) < sr * 0.15 or float(np.max(np.abs(x))) < 0.01:
                raise RuntimeError(f"empty TTS phrase: {body[:40]!r}")
            # Trim gTTS padding so pauses are exactly the ones we insert
            loud = np.where(np.abs(x) > 0.008)[0]
            if len(loud):
                pad = int(sr * 0.03)
                x = x[max(0, loud[0] - pad):min(len(x), loud[-1] + pad)]
            pause = _PAUSE.get(delim, 0.3) * (0.55 + 0.45 * human) \
                / math.sqrt(max(cfg["tempo"], 0.5)) * rng.uniform(0.85, 1.18)
            segments.append([x, pause, body])

    # Even out phrase loudness gently (keep some natural variation)
    rms = [float(np.sqrt(np.mean(x ** 2))) if len(x) else 0 for x, _, _ in segments]
    target = float(np.median([r for r in rms if r > 0])) if any(rms) else 0
    if target:
        for seg, r in zip(segments, rms):
            if r > 0:
                seg[0] = seg[0] * min(1.18, max(0.85, target / r))

    pieces = [np.zeros(int(sr * 0.06), dtype=np.float32)]
    for i, (x, pause, body) in enumerate(segments):
        pieces.append(x)
        if i == len(segments) - 1:
            pieces.append(np.zeros(int(sr * 0.18), dtype=np.float32))
            continue
        gap = np.zeros(int(sr * pause), dtype=np.float32)
        nxt = segments[i + 1][2]
        # Breathe in before a longer phrase, or after a long one
        if human >= 0.5 and (len(nxt) >= 38 or len(body) >= 55) and rng.random() < 0.8:
            breath = _breath(sr, rng.uniform(0.24, 0.34), rng,
                              peak=rng.uniform(0.024, 0.038))
            if len(gap) < len(breath) + int(sr * 0.08):
                gap = np.zeros(len(breath) + int(sr * 0.08), dtype=np.float32)
            gap[-len(breath):] += breath  # inhale right before speaking
        pieces.append(gap)
    audio = np.concatenate(pieces)
    audio = np.clip(audio, -0.98, 0.98)

    with tempfile.TemporaryDirectory() as d:
        wav_path, out = os.path.join(d, "in.wav"), os.path.join(d, "out.mp3")
        with wave.open(wav_path, "wb") as w:
            w.setnchannels(1); w.setsampwidth(2); w.setframerate(sr)
            w.writeframes((audio * 32767).astype("<i2").tobytes())
        final = []
        if human > 0.3:  # a hint of room, not an echo
            final.append("aecho=0.92:0.18:16:0.10")
        final.append("acompressor=threshold=-20dB:ratio=2:attack=8:release=180")
        final.append("loudnorm=I=-16:TP=-1.5:LRA=11")
        ffmpeg(["-i", wav_path, "-af", ",".join(final),
                "-codec:a", "libmp3lame", "-q:a", "3", "-ar", str(sr), out])
        return open(out, "rb").read()

# ElevenLabs via custom.elevenlabs surrogate; fallback to free Edge on error/quota
ELEVEN_HELPER=os.path.expanduser("~/workspace/custom-connectors/custom.elevenlabs/bin/elevenlabs.py")
_eleven_mod=None; _eleven_cooldown=0
def _eleven():
    global _eleven_mod
    if _eleven_mod is None:
        if os.environ.get("ELEVENLABS_API_KEY") or not os.path.exists(ELEVEN_HELPER):
            _eleven_mod=_EnvEleven()
        else:
            _eleven_mod=_load_helper(ELEVEN_HELPER,"mahadi_eleven")
    return _eleven_mod
ELEVEN_USAGE_FILE=os.path.join(DATA_DIR,"eleven_usage.json")
ELEVEN_MONTH_CAP=9500  # Free tier 10k chars/month guard
last_tts_engine="free"
def eleven_usage():
    import datetime as _dt
    key=_dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m")
    return int(_loadj(ELEVEN_USAGE_FILE,{}).get(key,0))
def _eleven_record(n):
    import datetime as _dt
    key=_dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m")
    store=_loadj(ELEVEN_USAGE_FILE,{}); store[key]=int(store.get(key,0))+n
    try: json.dump(store,open(ELEVEN_USAGE_FILE,"w"))
    except Exception: pass
def eleven_tts(text,voice_id):
    global _eleven_cooldown
    if time.time()<_eleven_cooldown: raise RuntimeError("elevenlabs cooldown")
    text=text[:600]
    if eleven_usage()+len(text)>ELEVEN_MONTH_CAP:
        raise RuntimeError("elevenlabs monthly character quota guard")
    try:
        data=_eleven().tts(text,voice_id)
        if not data or len(data)<1000: raise RuntimeError("elevenlabs empty audio")
        _eleven_record(len(text))
        return data
    except Exception as e:
        _eleven_cooldown=time.time()+1800
        log.warning("elevenlabs tts failed, cooldown 30m: %s",e); raise
_ELEVEN_FEMALE="21m00Tcm4TlvDq8ikWAM"; _ELEVEN_MALE="pNInz6obpgDQGcFmaJgB"
_ELEVEN_MALE_MODELS={"pradeep","bashkar","christopher","male","deep","announcer","oldman","robot","waz","mahfil","teacher","narrator","friendm","guy","ryan"}
def _eleven_voice_for(model,cfg):
    if cfg.get("engine")=="elevenlabs": return cfg["voice"]
    return _ELEVEN_MALE if model in _ELEVEN_MALE_MODELS else _ELEVEN_FEMALE
def _apply_voice_fx(data,cfg):
    pitch=cfg.get("pitch",1.0); tempo=cfg.get("tempo",1.0); extra=cfg.get("extra","")
    if abs(pitch-1)<0.01 and abs(tempo-1)<0.01 and not extra: return data
    try:
        with tempfile.TemporaryDirectory() as d:
            src=os.path.join(d,"in.mp3"); out=os.path.join(d,"out.mp3")
            open(src,"wb").write(data)
            af=[]
            if abs(pitch-1)>=0.01: af.append(f"rubberband=pitch={pitch}")
            if abs(tempo-1)>=0.01: af.append(f"atempo={tempo}")
            if extra: af.append(extra)
            ffmpeg(["-i",src,"-af",",".join(af),"-codec:a","libmp3lame","-q:a","3",out])
            return open(out,"rb").read()
    except Exception as e:
        log.warning("voice fx failed: %s",e); return data
def tts(text, model="female", pitch_override=None, extra_override=None):
    text = (text or "").strip()[:600] or "আসসালামু আলাইকুম, আমি Mahadi Ai"
    lang = "bn" if any("\u0980" <= c <= "\u09ff" for c in text) else "en"
    cfg = dict(VOICE_MODELS.get(model, VOICE_MODELS["nabanita"]))
    if pitch_override: cfg["pitch"] = pitch_override
    if extra_override is not None: cfg["extra"] = extra_override
    if cfg.get("en_only") and lang == "bn":
        model = cfg["en_only"]
        cfg = dict(VOICE_MODELS[model])
    global last_tts_engine
    if not pitch_override:
        # ElevenLabs first everywhere voice is needed; honest free fallback
        try:
            data=eleven_tts(text, _eleven_voice_for(model,cfg))
            last_tts_engine="elevenlabs"
            return _apply_voice_fx(data,cfg)
        except Exception:
            last_tts_engine="free-premium"
            if cfg.get("engine")=="elevenlabs":
                model="nabanita" if "female" in model or model.startswith("el_") and model not in ("el_charlie","el_george","el_roger","el_callum","el_brian") else "pradeep"
                cfg=dict(VOICE_MODELS[model])
    try:
        return _tts_humanized(text, lang, cfg, model)
    except Exception as e:
        log.warning("humanized tts failed (%s), falling back", e)
    if cfg.get("engine") == "edge":
        # Edge unreachable: same-gender humanized gTTS voice instead
        male_base = cfg.get("voice", "") in ("bn-BD-PradeepNeural", "bn-IN-BashkarNeural") or model in ("pradeep", "bashkar", "christopher", "male", "deep", "announcer", "oldman", "robot", "waz", "mahfil", "teacher", "narrator", "friendm", "guy", "ryan")
        fb = "male" if male_base else "female"
        # gTTS fallback cfg (no engine key): gentler pitch than before
        fb_cfg = {"label": fb, "pitch": 0.84 if male_base else 1.0,
                  "tempo": cfg.get("tempo", 1.0), "extra": ""}
        try:
            return _tts_humanized(text, lang, dict(fb_cfg), fb)
        except Exception as e:
            log.warning("gtts fallback failed (%s)", e)
            cfg = fb_cfg
    return _tts_plain(text, lang, cfg)

# ---------- voice clone (approx: pitch-matched TTS, NOT exact cloning) ----------
CLONE_FILE = os.path.join(DATA_DIR, "voice_clone.json")
def get_clone(chat):
    return _loadj(CLONE_FILE, {}).get(str(chat))
def save_clone(chat, profile):
    store = _loadj(CLONE_FILE, {}); store[str(chat)] = profile
    json.dump(store, open(CLONE_FILE, "w"))
def analyze_voice_pitch(data):
    """Median F0 (Hz) of a voice sample via autocorrelation; None if no clear voice."""
    import numpy as np
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, "sample.bin"); open(src, "wb").write(data)
        raw = subprocess.check_output(
            [ffmpeg_bin(), "-v", "error", "-i", src, "-ar", "16000", "-ac", "1", "-f", "f32le", "-"],
            timeout=120)
    x = np.frombuffer(raw, dtype=np.float32)
    if len(x) < 16000:  # under 1 second
        return None
    sr, frame, hop = 16000, 640, 320
    min_lag, max_lag = int(sr / 400), int(sr / 50)  # 50-400 Hz
    f0s, cents = [], []
    for start in range(0, len(x) - frame, hop):
        seg = x[start:start + frame].astype(np.float64)
        seg = seg - seg.mean()
        rms = float(np.sqrt(np.mean(seg ** 2)))
        if rms < 0.01:
            continue
        corr = np.correlate(seg, seg, mode="full")[frame - 1:]
        if corr[0] <= 0:
            continue
        corr = corr / corr[0]
        lag = min_lag + int(np.argmax(corr[min_lag:max_lag]))
        if corr[lag] < 0.35:
            continue
        f0s.append(sr / lag)
        spec = np.abs(np.fft.rfft(seg * np.hanning(frame)))
        freqs = np.fft.rfftfreq(frame, 1 / sr)
        if spec.sum() > 0:
            cents.append(float((freqs * spec).sum() / spec.sum()))
    if len(f0s) < 8:
        return None
    return {"f0": round(float(np.median(f0s)), 1),
            "centroid": round(float(np.median(cents)), 0) if cents else 0,
            "frames": len(f0s), "seconds": round(len(x) / sr, 1)}
_base_f0 = None
def base_tts_f0():
    """Measure the base gTTS voice pitch once, to compute clone ratio."""
    global _base_f0
    if _base_f0 is None:
        info = analyze_voice_pitch(_gtts_chunk("আসসালামু আলাইকুম, আমি Mahadi Ai, তুমি কেমন আছো", "bn"))
        _base_f0 = info["f0"] if info else 200.0
    return _base_f0
def make_clone_profile(data):
    info = analyze_voice_pitch(data)
    if not info:
        return None
    ratio = max(0.50, min(1.80, info["f0"] / base_tts_f0()))
    # brightness: darker voice -> gentle lowpass; brighter -> slight high shelf
    extra = "lowpass=f=5200" if info["centroid"] and info["centroid"] < 1400 else \
            ("equalizer=f=4500:width_type=o:width=1:g=3" if info["centroid"] > 2600 else "")
    return {**info, "ratio": round(ratio, 3), "extra": extra}
def send_clone_voice(chat, text):
    profile = get_clone(chat)
    if not profile:
        send_text(chat, "আগে /clone দিয়ে তোমার ভয়েসের নমুনা পাঠাও, তারপর ক্লোন ভয়েসে বলতে পারবো।")
        return
    typing(chat, "record_voice")
    if profile.get("eleven_voice_id"):
        try:
            api("sendVoice", {"chat_id": chat, "caption": "🎙 তোমার ElevenLabs ক্লোন ভয়েস"},
                files={"voice": ("voice.mp3", eleven_tts(text, profile["eleven_voice_id"]), "audio/mpeg")})
            return
        except Exception:
            pass
    api("sendVoice", {"chat_id": chat, "caption": "🎙 তোমার ক্লোন ভয়েস (আনুমানিক)"},
        files={"voice": ("voice.mp3", tts(text, "female", pitch_override=profile["ratio"],
                                          extra_override=profile.get("extra", "")), "audio/mpeg")})
CLONE_HELP = ("🎙 ভয়েস ক্লোন\n\n"
    "তোমার গলার একটা ভয়েস মেসেজ পাঠাও (৫–১৫ সেকেন্ড, পরিষ্কার করে কথা বলো)।\n"
    "আমি তোমার গলার পিচ (সুর) মেপে সেইরকম সুরে ভয়েস বানিয়ে দেবো।\n\n"
    "তারপর শুধু লেখা পাঠালেই ক্লোন ভয়েসে শুনবে — কমান্ড লাগবে না।\n"
    "ক্লোন মুছতে: /clone off\n\n"
    "⚠️ সত্যি কথা: এটা হুবহু ক্লোন না — তোমার পিচের কাছাকাছি সুর মেলানো আনুমানিক ভয়েস, "
    "শুনতে কিছুটা তোমার মতো লাগতে পারে, একদম একরকম হবে না।")

def send_voice(chat, text, model):
    typing(chat, "record_voice")
    api("sendVoice", {"chat_id": chat, "caption": VOICE_MODELS[model]["label"]},
        files={"voice": ("voice.mp3", tts(text, model), "audio/mpeg")})

# ---------- media quality ----------
def ffmpeg_bin():
    """System ffmpeg locally; imageio-ffmpeg's bundled binary on Render."""
    import shutil
    b = os.environ.get("FFMPEG_BIN") or shutil.which("ffmpeg")
    if b: return b
    try:
        import imageio_ffmpeg; return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception: return "ffmpeg"

def ffmpeg(args):
    subprocess.run([ffmpeg_bin(), "-y", "-loglevel", "error", *args], check=True, capture_output=True, timeout=600)

def enhance_image(data):
    """Upscale to 1080x1920, color grade, sharpen -> high quality JPEG."""
    with tempfile.TemporaryDirectory() as d:
        src, out = os.path.join(d, "in.jpg"), os.path.join(d, "out.jpg")
        open(src, "wb").write(data)
        vf = ("scale=1080:1920:force_original_aspect_ratio=increase:flags=lanczos,crop=1080:1920,"
              "eq=saturation=1.18:contrast=1.06:brightness=0.02,unsharp=5:5:0.8:5:5:0.0")
        ffmpeg(["-i", src, "-vf", vf, "-q:v", "2", out])
        return open(out, "rb").read()


# ---------- Bangla fonts for image/poster ----------
BANGLA_FONTS = {
 "galada": {"label": "✒️ Galada (গালাদা)", "path": "~/.fonts/Galada-Regular.ttf",
            "aliases": ("galada", "গালাদা", "গ্যালাডা")},
 "tiro":   {"label": "📜 Tiro Bangla (তিরো বাংলা)", "path": "~/.fonts/TiroBangla-Regular.ttf",
            "aliases": ("tiro", "tirobangla", "তিরো")},
 "atma":   {"label": "🎨 Atma (আত্মা)", "path": "~/.fonts/Atma-Bold.ttf",
            "aliases": ("atma", "আত্মা")},
 "hind":   {"label": "🔤 Hind Siliguri (হিন্দ শিলিগুড়ি)", "path": "~/.fonts/HindSiliguri-Bold.ttf",
            "aliases": ("hind", "hindsiliguri", "শিলিগুড়ি", "হিন্দ")},
 "baloo":  {"label": "✨ Baloo Da 2 (আধুনিক)", "path": "~/.fonts/BalooDa2-ExtraBold.ttf",
            "aliases": ("baloo", "balooda", "বালু", "আধুনিক")},
}
FONT_PREFS_FILE = os.path.join(DATA_DIR, "font_prefs.json")
def get_font_pref(chat):
    try:
        v = _loadj(FONT_PREFS_FILE, {}).get(str(chat), "galada")
        return v if v in BANGLA_FONTS else "galada"
    except Exception:
        return "galada"
def set_font_pref(chat, name):
    d = _loadj(FONT_PREFS_FILE, {}); d[str(chat)] = name
    json.dump(d, open(FONT_PREFS_FILE, "w"), ensure_ascii=False)
def parse_font_prefix(prompt):
    """'/image galada: লেখা' -> (font, rest). No prefix -> (None, prompt)."""
    m = re.match(r"^([A-Za-z\u0980-\u09FF]+)\s*[:：]\s*(.+)$", prompt.strip(), re.S)
    if m:
        key = m.group(1).lower()
        for name, f in BANGLA_FONTS.items():
            if key == name or key in f["aliases"]:
                return name, m.group(2).strip()
    return None, prompt
def font_keyboard(chat):
    cur = get_font_pref(chat)
    rows = [[{"text": ("✅ " if k == cur else "") + f["label"],
              "callback_data": f"font:{k}"}] for k, f in BANGLA_FONTS.items()]
    return {"inline_keyboard": rows}
def send_font_menu(chat):
    send_text(chat, "🔤 পোস্টার/ছবির বাংলা ফন্ট বেছে নাও:\n"
              "Galada, Tiro Bangla, Atma, Hind Siliguri, Baloo Da 2 (আধুনিক)\n"
              "তারপর শুধু লেখা পাঠালেই পোস্টার বানাবো", reply_markup=font_keyboard(chat))

# ---------- Per-user daily Nano Banana limit (Mahadi, 29 Dec 2026) ----------
# Protect the shared Gemini free quota: image generation + photo edit
# COMBINED max 7 per user per Asia/Dhaka day (Mahadi: 6-7/day). Admin exempt. An attempt
# is counted when it is about to reach Gemini (success or 429 alike);
# attempts blocked by this limit never call Gemini and cost no credits.
# Counts persist in DATA_DIR/image_usage.json (on Render DATA_DIR is
# ephemeral, so counts reset on redeploy/restart - disclosed caveat).
IMAGE_DAILY_LIMIT = 7
IMAGE_USAGE_FILE = os.path.join(DATA_DIR, "image_usage.json")
_image_lock = threading.Lock()
IMAGE_LIMIT_MSG = "আজকের ছবির লিমিট শেষ (দিনে ৭টা)। কাল আবার বানাতে পারবে।"
def _image_used(chat):
    d = _loadj(IMAGE_USAGE_FILE, {})
    rec = (d.get(str(chat)) or {}) if isinstance(d, dict) else {}
    return int(rec.get("count", 0) or 0) if rec.get("date") == _flow_today() else 0
def image_remaining(chat):
    if is_admin(chat): return IMAGE_DAILY_LIMIT
    return max(0, IMAGE_DAILY_LIMIT - _image_used(chat))
def image_reserve(chat):
    """Count one Gemini-bound image attempt. (ok, remaining_after).
    Admin exempt and not counted."""
    if is_admin(chat):
        return (True, IMAGE_DAILY_LIMIT)
    with _image_lock:
        d = _loadj(IMAGE_USAGE_FILE, {})
        if not isinstance(d, dict): d = {}
        rec = d.get(str(chat)) or {}
        if rec.get("date") != _flow_today():
            rec = {"date": _flow_today(), "count": 0,
                   "total": int(rec.get("total", 0) or 0)}
        if rec["count"] >= IMAGE_DAILY_LIMIT:
            d[str(chat)] = rec
            json.dump(d, open(IMAGE_USAGE_FILE, "w"), ensure_ascii=False)
            return (False, 0)
        rec["count"] += 1; rec["total"] = int(rec.get("total", 0) or 0) + 1
        d[str(chat)] = rec
        json.dump(d, open(IMAGE_USAGE_FILE, "w"), ensure_ascii=False)
        return (True, max(0, IMAGE_DAILY_LIMIT - rec["count"]))
def image_limit_line(chat):
    if is_admin(chat):
        return "🖼 ছবি: admin — তোমার জন্য দিনের লিমিট নেই।"
    return (f"🖼 আজ বাকি ছবি: {_bn_num(image_remaining(chat))}/"
            f"{_bn_num(IMAGE_DAILY_LIMIT)}টা (ছবি বানানো + এডিট মিলিয়ে দিনে ৭টা)")

# ---------- Image model: Nano Banana ONLY ----------
# Mahadi (28 Dec 2026): remove every other image model; keep only
# Nano Banana (Gemini gemini-2.5-flash-image) in the menu. No Sana /
# Flux / Turbo fallback: if Gemini quota (429) is exhausted the bot
# says so honestly and asks to retry later instead of silently
# switching to another model that could change a person's face.
IMAGE_MODELS = {
 "nanobanana": {"label": "🍌 Nano Banana — Gemini API মডেল", "api": ("gemini",),
   "aliases": ("nanobanana", "nano-banana", "nano", "banana", "gemini", "জেমিনি", "ন্যানোব্যানানা", "ন্যানো", "মেনুব্যানানা")},
}
# Old model names typed from habit / old buttons: strip the prefix and
# still use Nano Banana, so the prompt itself is never polluted.
LEGACY_IMAGE_PREFIXES = ("flux", "ফ্লাক্স", "turbo", "টার্বো", "sana", "সানা")
IMAGE_PREFS_FILE = os.path.join(DATA_DIR, "image_prefs.json")
def get_image_pref(chat):
    return "nanobanana"
def set_image_pref(chat, name):
    d = _loadj(IMAGE_PREFS_FILE, {}); d[str(chat)] = "nanobanana"
    json.dump(d, open(IMAGE_PREFS_FILE, "w"), ensure_ascii=False)
def parse_image_model_prefix(prompt):
    m = re.match(r"^([A-Za-z\u0980-\u09FF\-]+)\s*[:：]\s*(.+)$", prompt.strip(), re.S)
    if m:
        key = m.group(1).lower()
        if key in LEGACY_IMAGE_PREFIXES:
            return "nanobanana", m.group(2).strip()
        for name, f in IMAGE_MODELS.items():
            if key == name or key in f["aliases"]:
                return name, m.group(2).strip()
    return None, prompt
def image_model_keyboard(chat):
    rows = [[{"text": "✅ " + f["label"],
              "callback_data": f"imgmodel:{k}"}] for k, f in IMAGE_MODELS.items()]
    return {"inline_keyboard": rows}
def send_image_model_menu(chat):
    send_text(chat, "🍌 ছবির মডেল শুধু একটাই: Nano Banana (Gemini API মডেল)\n"
              "আগের অন্য মডেলগুলো সরিয়ে দেওয়া হয়েছে — সুন্দর ছবি প্রম্পট অনুযায়ীই তৈরি হবে।\n"
              "👤 মানুষের ছবিতে মুখ বদলাবে না: একই মুখ, একই চেহারা রাখার নির্দেশ প্রতিটা প্রম্পটে যোগ করা হয়। "
              "নিজের ছবি এডিট করতে ছবিটা পাঠিয়ে ক্যাপশনে লেখো কী বদলাবে (যেমন: ব্যাকগ্রাউন্ড বদলে গ্রাম করো, মুখ একই রাখো)।\n"
              f"{image_limit_line(chat)}\n"
              "তারপর শুধু বর্ণনা লিখলেই ছবি বানাবো — কমান্ড লাগবে না\n"
              "অথবা সরাসরি: /image a cute cat\n"
              "⚠️ Gemini-র ফ্রি লিমিট শেষ হলে অন্য মডেলে যাবো না; তখন একটু পরে আবার চেষ্টা করতে বলবো।",
              reply_markup=image_model_keyboard(chat))
    set_pending(chat, "image", announce=False)

# Face-identity guard appended to EVERY image prompt (text or edit):
# a generated/edited person must keep the same face, never a swapped,
# beautified-into-someone-else, or distorted face.
FACE_PRESERVE_PROMPT = (
    "IMPORTANT face rule: if any person or face appears, keep the face "
    "completely unchanged and true to the description/reference — same "
    "identity, same facial features, eyes, nose, lips, jawline, skin tone, "
    "age and expression; do not change, swap, reshape or beautify the face "
    "into a different person; natural symmetrical face, correct eyes and "
    "hands, accurate anatomy, no distorted face, no extra fingers")

# ---------- Flow Video (old video feature removed) ----------
# Mahadi (28 Dec 2026): remove the old Veo-style video feature/models;
# keep only Flow Video: prompt (Text-to-Video) or photo (Frames-to-Video)
# -> Nano Banana image + cinematic camera motion, 8s, 1080x1920.
# Honest limit: this is NOT Google Flow/Veo and not true AI motion of a
# character; real Veo needs a paid API key. Cost: FLOW_VIDEO_COST credits.
def flow_studio_keyboard(chat):
    st = flow_settings(chat); bal = flow_balance(chat)
    def mark(mode): return ("✅ " if st["mode"] == mode else "") + FLOW_MODES[mode][0]
    return {"inline_keyboard": [
        [{"text": mark("text"), "callback_data": "flowmode:text"},
         {"text": mark("image"), "callback_data": "flowmode:image"}],
        [{"text": mark("frames"), "callback_data": "flowmode:frames"},
         {"text": mark("ingredients"), "callback_data": "flowmode:ingredients"}],
        [{"text": mark("edit"), "callback_data": "flowmode:edit"},
         {"text": mark("extend"), "callback_data": "flowmode:extend"}],
        [{"text": f"⏱ {st['duration']}s", "callback_data": "flowset:duration"},
         {"text": f"📐 {st['aspect']}", "callback_data": "flowset:aspect"},
         {"text": f"🎞 {st['resolution']}", "callback_data": "flowset:resolution"}],
        [{"text": f"🎟️ {bal} ক্রেডিট • এই ভিডিও {flow_cost(chat)}", "callback_data": "flowcredits"},
         {"text": "🎁 আজকের ৫০ নাও", "callback_data": "flowclaim"}],
        [{"text": "🚀 Grok ভিডিও", "callback_data": "grokvideo"},
         {"text": "🎞 Vids ভিডিও", "callback_data": "vids"}],
        [{"text": "🌐 সব ফিচার", "callback_data": "menu"},
         {"text": "❌ বাতিল", "callback_data": "act:cancel"}]]}
def send_flow_menu(chat):
    st = flow_settings(chat); bal = flow_balance(chat)
    mode = st["mode"]
    how = {"text": "✍️ এখন শুধু বর্ণনা লেখো — যেমন: বৃষ্টিতে গ্রামের রাস্তা, cinematic, dialogue in Bangla",
           "image": "🖼 এখন একটা ছবি পাঠাও (ক্যাপশনে কী নড়বে লেখো)",
           "frames": "🎞 প্রথম ফ্রেমের ছবি পাঠাও, তারপর শেষ ফ্রেমের ছবি — দুটোর মাঝের ভিডিও হবে",
           "ingredients": "🧩 রেফারেন্স ছবি পাঠাও (সর্বোচ্চ ৬টা, চরিত্র/জিনিস একই থাকবে), শেষে বর্ণনা লেখো",
           "edit": "✏️ আগের Flow Video বদলাতে বর্ণনা লেখো, অথবা নিজের ভিডিও পাঠিয়ে ক্যাপশনে বদলটা লেখো",
           "extend": "➕ আগের Flow Video বাড়াতে বর্ণনা লেখো, অথবা নিজের ভিডিও পাঠাও"}[mode]
    send_text(chat, "🎬 Flow Video Studio — Gemini Omni Flash\n"
              f"🎟️ ক্রেডিট: {bal}  •  এই সেটিংসে ভিডিও: {flow_cost(chat)} ক্রেডিট "
              f"({st['duration']}s, {st['aspect']}, {st['resolution']})\n"
              f"মোড: {FLOW_MODES[mode][0]}\n{how}\n\n"
              "সব ফিচার: Text / Image / Frames / Ingredients-to-Video, Edit, Extend — "
              "আসল Gemini Omni 1.2 Flash (শব্দসহ) দিয়ে চেষ্টা হবে।\n"
              "⚠️ Omni API paid tier-এর: লিমিট/ব্যালেন্স শেষ থাকলে Nano Banana ছবি + "
              "ক্যামেরা মুভমেন্টের বিকল্প ভিডিও দেবো, ক্যাপশনে সৎভাবে লেখা থাকবে। "
              "ভিডিও একদম না হলে ক্রেডিট ফেরত। পুরোনো ভিডিও ফিচার সরিয়ে দেওয়া হয়েছে।",
              reply_markup=flow_studio_keyboard(chat))
    set_pending(chat, "flowvideo", announce=False)

def _bangla_font(size, font_name="galada"):
    """Galada/Hind Siliguri (then other Bangla fonts) with Raqm shaping,
    so conjuncts (ক্ষ, স্ত্রী, কৃষ্ণ) and vowel signs never break apart."""
    from PIL import ImageFont
    if font_name not in BANGLA_FONTS: font_name = "galada"
    order = [font_name, "baloo", "hind", "galada", "tiro", "atma"]
    seen = []
    for k in order:
        if k not in seen: seen.append(k)
    paths = [os.path.join(BASE, "fonts", os.path.basename(BANGLA_FONTS[k]["path"]))
             for k in seen]
    paths += [os.path.expanduser(BANGLA_FONTS[k]["path"]) for k in seen]
    paths += ["/usr/share/fonts/truetype/noto/NotoSansBengali-Bold.ttf",
              "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"]
    for path in paths:
        if os.path.exists(path):
            try:
                return ImageFont.truetype(path, size,
                                          layout_engine=ImageFont.Layout.RAQM)
            except Exception:
                try: return ImageFont.truetype(path, size)
                except Exception: pass
    return ImageFont.load_default()

def _split_long_word(draw, word, font, max_w):
    """Split one over-wide word at grapheme-safe points only (never
    before a vowel sign/virama, never right after a virama)."""
    if draw.textlength(word, font=font, language="bn") <= max_w:
        return [word]
    parts, cur = [], ""
    for i, ch in enumerate(word):
        trial = cur + ch
        nxt = word[i + 1] if i + 1 < len(word) else ""
        safe = not (unicodedata.combining(nxt)
                    or unicodedata.category(nxt) in ("Mn", "Mc", "Me")
                    or nxt in "\u09cd\u200c\u200d" or ch in "\u09cd\u200c\u200d")
        if cur and safe and draw.textlength(trial, font=font, language="bn") > max_w:
            parts.append(cur); cur = ch
        else:
            cur = trial
    if cur: parts.append(cur)
    return parts

def _wrap_caption(draw, text, font, max_w):
    """Wrap by shaped pixel width, word by word; a single word wider
    than the box is split only at grapheme-safe points."""
    lines, cur = [], ""
    words = []
    for w in fix_text(text).split():
        words.extend(_split_long_word(draw, w, font, max_w))
    for w in words:
        trial = (cur + " " + w).strip()
        if cur and draw.textlength(trial, font=font, language="bn") > max_w:
            lines.append(cur); cur = w
        else:
            cur = trial
    if cur: lines.append(cur)
    return lines

def overlay_caption(image_data, caption, font_name="galada"):
    """Burn a Bangla caption onto a 1080x1920 image correctly.
    Short headline -> Galada; longer caption -> Hind Siliguri Bold.
    Rendered with PIL+Raqm (language='bn'), NOT ffmpeg drawtext and
    NOT left to the AI image model, both of which break Bangla."""
    caption = fix_text(caption).strip()
    if not caption:
        return image_data
    import io as _io
    from PIL import Image, ImageDraw, ImageOps
    img = Image.open(_io.BytesIO(image_data)).convert("RGB")
    img = ImageOps.fit(img, (1080, 1920), method=Image.LANCZOS)
    d = ImageDraw.Draw(img, "RGBA")
    use_font = font_name if len(caption) <= 60 else "hind"
    size = 72
    while size > 26:
        f = _bangla_font(size, use_font)
        lines = _wrap_caption(d, caption, f, 1080 - 300)
        if len(lines) <= 5:
            break
        size -= 6
    f = _bangla_font(size, use_font)
    lines = _wrap_caption(d, caption, f, 1080 - 300)
    if len(lines) > 5:  # keep whole caption, mark the cut visibly
        lines = lines[:5]
        lines[-1] = safe_truncate(lines[-1], max(4, len(lines[-1]) - 1)) + "…"
    line_h = int(size * 1.5)
    box_h = line_h * len(lines) + 56
    # Inset well inside the frame: the Ken Burns zoom crops ~8% off
    # every edge, which would otherwise clip the caption pill.
    y0 = 1920 - 240 - box_h
    d.rounded_rectangle([110, y0, 970, y0 + box_h], radius=36,
                        fill=(0, 0, 0, 165))
    y = y0 + 28 + line_h // 2
    for line in lines:
        d.text((540, y), line, font=f, fill=(255, 255, 255), anchor="mm",
               stroke_width=2, stroke_fill=(0, 0, 0),
               language="bn", direction="ltr")
        y += line_h
    buf = _io.BytesIO(); img.save(buf, "JPEG", quality=94)
    return buf.getvalue()

def _local_poster(prompt, font_name="galada"):
    """Last-resort local artwork so /image always delivers a picture."""
    import io as _io
    from PIL import Image, ImageDraw, ImageFont
    W, H = 1080, 1920
    seed = int(hashlib.md5(prompt.encode()).hexdigest()[:6], 16)
    rng = random.Random(seed)
    top = tuple(rng.randint(10, 90) for _ in range(3))
    bottom = tuple(rng.randint(90, 220) for _ in range(3))
    img = Image.new("RGB", (W, H))
    px = img.load()
    for y in range(H):
        f = y / H
        c = tuple(int(top[i] + (bottom[i] - top[i]) * f) for i in range(3))
        for x in range(0, W, 4):
            for dx in range(4):
                px[x + dx, y] = c
    d = ImageDraw.Draw(img, "RGBA")
    for _ in range(90):  # stars / bokeh
        x, y, r = rng.randint(0, W), rng.randint(0, H), rng.randint(2, 26)
        d.ellipse([x - r, y - r, x + r, y + r], fill=(255, 255, 255, rng.randint(25, 110)))
    # sun/moon + hills
    d.ellipse([W // 2 - 190, 420, W // 2 + 190, 800], fill=(255, 214, 120, 235))
    d.polygon([(0, 1500), (360, 1180), (720, 1500), (1080, 1220), (1080, 1920), (0, 1920)],
              fill=(20, 60, 45, 235))
    d.polygon([(0, 1650), (420, 1400), (1080, 1680), (1080, 1920), (0, 1920)],
              fill=(12, 40, 32, 245))
    # Proper Bengali shaping: Raqm layout engine; chosen Bangla font
    # (Galada/Tiro/Atma/Hind) first, the rest as fallback chain.
    def font(size):
        order = [font_name] + [k for k in BANGLA_FONTS if k != font_name]
        paths = [os.path.expanduser(BANGLA_FONTS[k]["path"]) for k in order]
        paths += ["/usr/share/fonts/truetype/noto/NotoSansBengali-Bold.ttf",
                  "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"]
        for path in paths:
            if os.path.exists(path):
                try:
                    return ImageFont.truetype(path, size,
                                              layout_engine=ImageFont.Layout.RAQM)
                except Exception:
                    try: return ImageFont.truetype(path, size)
                    except Exception: pass
        return ImageFont.load_default()
    text = fix_text(prompt).strip()
    # Wrap by measured pixel width (shaped), never by character count,
    # so conjuncts are never split across lines.
    size = 64
    while size > 26:
        f = font(size)
        lines = _wrap_caption(d, text, f, W - 140)
        if len(lines) <= 7:
            break
        size -= 6
    lines = _wrap_caption(d, text, font(size), W - 140)
    if len(lines) > 7:
        lines = lines[:7]
        lines[-1] = safe_truncate(lines[-1], max(4, len(lines[-1]) - 1)) + "…"
    y = 950 - max(0, len(lines) - 3) * int(size * 0.7)
    for line in lines:
        d.text((W // 2, y), line, font=font(size), fill=(255, 255, 255),
               anchor="mm", stroke_width=3, stroke_fill=(0, 0, 0),
               language="bn", direction="ltr")
        y += int(size * 1.45)
    d.text((W // 2, H - 110), "Mahadi Ai", font=font(54), fill=(255, 230, 160),
           anchor="mm", stroke_width=2, stroke_fill=(0, 0, 0),
           language="bn", direction="ltr")
    buf = _io.BytesIO(); img.save(buf, "JPEG", quality=92)
    return buf.getvalue()

def _valid_image(data):
    if len(data) < 5000: return False
    if not (data[:3] == b"\xff\xd8\xff" or data[:8] == b"\x89PNG\r\n\x1a\n"
            or data[:4] == b"RIFF"): return False
    try:
        import io as _io
        from PIL import Image
        Image.open(_io.BytesIO(data)).verify()
    except Exception:
        return False
    return True

def _gemini_image(full_prompt):
    """Real Gemini Nano Banana bytes, or None on quota/error.
    No other image model is used as a fallback."""
    if not _gemini_ready("image"): return None
    try:
        data, mime = _gemini().image(full_prompt)
        if data and _valid_image(data):
            log.info("image ok gemini %s %d bytes", mime, len(data))
            return data
        log.warning("gemini image: no valid image returned")
        _gemini_cooldown["image"] = time.time() + 300
    except Exception as e:
        _gemini_failed("image", e)
    return None

def _gemini_image_edit(image_data, prompt):
    """Nano Banana edit of the user's own photo, face unchanged.
    Returns bytes or None (quota/error) — never another model, so a
    fallback can never change the person's face."""
    if not _gemini_ready("image"): return None
    mime = ("image/png" if image_data[:8] == b"\x89PNG\r\n\x1a\n"
            else "image/webp" if image_data[:4] == b"RIFF" else "image/jpeg")
    full = ("Edit this exact photo. " + FACE_PRESERVE_PROMPT + ". "
            "Keep the same person, same face, same hairstyle and same body "
            "proportions; only make this change: " + (prompt or
            "enhance quality, lighting and sharpness only") +
            ". Photorealistic, seamless, natural skin texture, ultra detailed, "
            "cinematic lighting, no text, no letters, no watermark.")
    try:
        data, out_mime = _gemini().image_edit(image_data, mime, full)
        if data and _valid_image(data):
            log.info("image edit ok gemini %s %d bytes", out_mime, len(data))
            return data
        log.warning("gemini image edit: no valid image returned")
        _gemini_cooldown["image"] = time.time() + 300
    except Exception as e:
        _gemini_failed("image", e)
    return None

def _finish_image(data, prompt, font_name, info, source):
    try: data = enhance_image(data)
    except Exception: pass
    if re.search(r"[\u0980-\u09FF]", prompt):
        try: data = overlay_caption(data, prompt, font_name)
        except Exception as e: log.warning("caption overlay %s", e)
    if info is not None: info["source"] = source
    return data

def image_from_text(prompt, font_name="galada", model_name="nanobanana", info=None, chat=None):
    """Nano Banana ONLY. Returns image bytes, or None if Gemini quota/
    error — caller tells the user honestly; no Sana/Flux/Turbo/local
    substitute picture is passed off as the requested image."""
    # AI image models garble Bangla lettering, so forbid text in the
    # generated picture and burn the Bangla caption on afterwards
    # with Galada/Hind Siliguri + Raqm (overlay_caption).
    if chat is not None and _gemini_ready("image"):
        # Caller did not reserve (e.g. Flow Video fallback): count this
        # Nano Banana attempt against the user's daily limit. Blocked
        # users never reach Gemini. In cooldown no call is made, so
        # nothing is counted.
        ok, _rem = image_reserve(chat)
        if not ok:
            if info is not None: info["source"] = "image_limit"
            return None
    low = prompt.lower()
    cartoonish = any(w in low for w in ("cartoon", "anime", "3d", "pixar",
                                        "illustration", "কার্টুন", "অ্যানিমে"))
    style = (", rich detail, balanced composition, consistent character design"
             if cartoonish else
             ", photorealistic, natural skin texture, accurate anatomy, "
             "rich detail, balanced composition")
    full = (prompt + style + ". " + FACE_PRESERVE_PROMPT +
            ", ultra detailed, cinematic lighting, vibrant colors, "
            "sharp focus, high quality, no text, no letters, no words, no watermark")
    data = _gemini_image(full)
    if data:
        return _finish_image(data, prompt, font_name, info, "gemini")
    log.warning("image: Nano Banana unavailable (quota/error), no fallback model")
    if info is not None: info["source"] = "unavailable"
    return None

def extract_image_intent(text):
    """Natural prompt -> image prompt, or None. 'সামোসার ছবি বানাও',
    'ছবি বানাও: একটা বিড়াল', 'draw a cat', 'samosa er chobi banao'
    must MAKE an image, not fall through to chat text."""
    t = text.strip()
    low = t.lower()
    if re.search(r"কীভাবে|কিভাবে|how to|how do|কেন ছবি", low):
        return None
    m = re.match(r"^(?:ছবি|পিকচার|ইমেজ|image|picture|photo|pic|chobi|chhobi)\s*"
                 r"(?:বানাও|বানিয়ে দাও|বানিয়ে দাও|বানিয়ে|বানিয়ে|তৈরি করো|আঁকো|দাও|banao|banau|bana|dao|de|of|:|-)\s*[:\-]?\s*(.+)$",
                 t, re.I | re.S)
    if m and len(m.group(1).strip()) >= 2:
        return m.group(1).strip()
    m = re.match(r"^(?:একটা|একটি|a|an|the)?\s*(.+?)\s*(?:-এর|এর)?\s*"
                 r"(?:ছবি|পিকচার|ইমেজ)\s*(?:বানাও|বানিয়ে দাও|বানিয়ে দাও|তৈরি করো|আঁকো|দাও|চাই)\s*[!.।]*$",
                 t, re.I | re.S)
    if m and len(m.group(1).strip()) >= 2:
        return m.group(1).strip()
    m = re.match(r"^(.+?)\s+(?:er\s+)?(?:chobi|chhobi|pic|picture|image|photo)\s+"
                 r"(?:banao|banau|bana|dao|de|chai)\s*[!.]*$", t, re.I | re.S)
    if m and len(m.group(1).strip()) >= 2:
        return m.group(1).strip()
    m = re.match(r"^(?:draw|generate|create|make|paint)\s+(?:me\s+)?(?:an?\s+|the\s+)?"
                 r"(?:image|picture|photo|pic)?\s*(?:of\s+)?(.+)$", t, re.I | re.S)
    if m and len(m.group(1).strip()) >= 2 and not re.search(
            r"\b(script|story|video|title|hashtag|caption|quiz|song|poem)\b", low):
        return m.group(1).strip()
    if re.fullmatch(r"(?:ছবি|পিকচার|image|picture|photo|pic|chobi)\s*"
                    r"(?:বানাও|বানিয়ে দাও|বানিয়ে দাও|চাই|banao|dao)?\s*[!.।]*", t, re.I):
        return ""   # wants an image, no description yet -> ask + pending
    return None

def send_image_prompt(chat, prompt):
    """One path for /image, natural-language intent and pending prompt:
    Nano Banana only; on quota it says so instead of using another model."""
    if not feature_on("image"):
        return send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।")
    mname, prompt = parse_image_model_prefix(prompt)
    fname, prompt = parse_font_prefix(prompt)
    mname = "nanobanana"
    if _gemini_ready("image"):
        ok, _rem = image_reserve(chat)
        if not ok:
            # Blocked by per-user limit: no Gemini call, credits the
            # caller deducted are refunded in full.
            feature_refund(chat, "image")
            send_text(chat, IMAGE_LIMIT_MSG)
            return
    typing(chat, "upload_photo")
    send_text(chat, "🍌 Nano Banana দিয়ে ছবি বানাচ্ছি... একটু সময় লাগতে পারে।\n"
              + image_limit_line(chat))
    info = {}
    img = image_from_text(prompt, fname or get_font_pref(chat), mname, info=info)
    if not img:
        feature_refund(chat, "image")
        send_text(chat, "⚠️ এখন Nano Banana-র ফ্রি লিমিট শেষ, তাই ছবিটা বানাতে পারলাম না। 🎟️ ১০ ক্রেডিট ফেরত দেওয়া হয়েছে। "
                        "অন্য মডেলে যাবো না — ফ্রি কোটা কাল রিসেট হবে, তখন আবার একই বর্ণনা পাঠাও (বা Gemini billing চালু করলে লিমিট বাড়বে), "
                        "তখন Nano Banana দিয়েই বানাবো।")
        set_pending(chat, "image", announce=False)
        return
    note = "\n🍌 Nano Banana (Gemini API মডেল) দিয়ে তৈরি।"
    api("sendPhoto", {"chat_id": chat, "caption": safe_truncate(prompt, 180) + note},
        files={"photo": ("mahadi-ai.jpg", img, "image/jpeg")})
    api("sendDocument", {"chat_id": chat, "caption": "📥 ফুল কোয়ালিটি (1080×1920)"},
        files={"document": ("mahadi-ai-1080x1920.jpg", img, "image/jpeg")})

def send_image_edit(chat, image_data, prompt):
    """User's own photo + caption -> Nano Banana edit, face unchanged."""
    if not feature_on("image"):
        return send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।")
    if _gemini_ready("image") and image_remaining(chat) <= 0 and not is_admin(chat):
        # Blocked before any credit deduction or Gemini call.
        send_text(chat, IMAGE_LIMIT_MSG)
        return
    if not charge_feature(chat, "image_edit"):
        return
    if _gemini_ready("image"):
        ok, _rem = image_reserve(chat)
        if not ok:
            feature_refund(chat, "image_edit")
            send_text(chat, IMAGE_LIMIT_MSG)
            return
    typing(chat, "upload_photo")
    send_text(chat, "🍌 Nano Banana দিয়ে ছবিটা এডিট করছি — মুখ একদম একই থাকবে, বদলাবে না...\n"
              + image_limit_line(chat))
    img = _gemini_image_edit(image_data, prompt)
    if not img:
        feature_refund(chat, "image_edit")
        send_text(chat, "⚠️ এখন Nano Banana-র ফ্রি লিমিট শেষ, তাই এডিটটা করতে পারলাম না। 🎟️ ১০ ক্রেডিট ফেরত দেওয়া হয়েছে। "
                        "মুখ বদলে যেতে পারে বলে অন্য মডেল ব্যবহার করবো না — ফ্রি কোটা কাল রিসেট হবে, তখন ছবিটা আবার পাঠাও।")
        return
    try: img = enhance_image(img)
    except Exception: pass
    api("sendPhoto", {"chat_id": chat,
                      "caption": "🍌 Nano Banana দিয়ে এডিট — মুখ একই রাখা হয়েছে।"},
        files={"photo": ("mahadi-ai-edit.jpg", img, "image/jpeg")})
    api("sendDocument", {"chat_id": chat, "caption": "📥 ফুল কোয়ালিটি এডিট"},
        files={"document": ("mahadi-ai-edit.jpg", img, "image/jpeg")})

def download_file(file_id):
    info = api("getFile", {"file_id": file_id})["result"]
    url = f"https://api.telegram.org/file/bot{surrogate()}/{info['file_path']}"
    return urllib.request.urlopen(url, timeout=120).read()

def ken_burns(image, seconds=8, caption=None, font_name="galada"):
    """Flow Video render: cinematic push-in + pan, 1080x1920 30fps,
    supersampled and graded. Camera motion only, not real Veo motion.
    Bangla caption is burned on with Galada/Hind+Raqm before ffmpeg,
    never with drawtext (which breaks conjuncts)."""
    if caption:
        try: image = overlay_caption(image, caption, font_name)
        except Exception as e: log.warning("video caption overlay %s", e)
    with tempfile.TemporaryDirectory() as d:
        src, out = os.path.join(d, "in.jpg"), os.path.join(d, "out.mp4")
        open(src, "wb").write(image)
        frames = seconds * 24
        zp = (f"zoompan=z='1+0.30*on/{frames}':d={frames}:"
              f"x='(iw-iw/zoom)*on/{frames}':y='ih/2-(ih/zoom/2)':s=720x1280:fps=24")
        grade = "eq=saturation=1.28:contrast=1.10:brightness=0.02"
        # Render free = 512MB RAM: 720x1280/veryfast so fallback
        # actually finishes instead of OOM/timeout (was 2160x3840).
        vf = ("scale=1080:1920:force_original_aspect_ratio=increase:flags=bilinear,crop=1080:1920,"
              + zp + "," + grade + ","
              f"fade=t=in:st=0:d=0.5,fade=t=out:st={seconds-0.5}:d=0.5,format=yuv420p")
        ffmpeg(["-loop", "1", "-i", src, "-vf", vf, "-t", str(seconds),
                "-c:v", "libx264", "-preset", "veryfast", "-crf", "23",
                "-movflags", "+faststart", out])
        return open(out, "rb").read()

def send_flow_video(chat, prompt="", image_data=None, images=None, video_data=None):
    """Flow Video via Gemini Omni 1.2 Flash (text/image/frames/
    ingredients/edit/extend). Cost = duration x per-second credits,
    refunded if no video at all. If Omni is unavailable (paid-tier
    balance/429), falls back honestly to Nano Banana + camera motion."""
    if not feature_on("video"):
        return send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।")
    st = flow_settings(chat); cost = flow_cost(chat)
    imgs = list(images or [])
    if image_data: imgs = [image_data] + imgs
    ok, bal = flow_spend(chat, cost)
    if not ok:
        send_text(chat, f"🎟️ ক্রেডিট কম! তোমার আছে {bal} ক্রেডিট, "
                  f"এই সেটিংসে লাগবে {cost} ক্রেডিট ({st['duration']}s, {st['resolution']})।\n"
                  f"🎁 আজকের ফ্রি {FLOW_DAILY_CREDITS} ক্রেডিট নাও (/claim), "
                  "অথবা 360p / কম সময় বেছে নাও।",
                  reply_markup=flow_studio_keyboard(chat))
        set_pending(chat, "flowvideo", announce=False)
        return False
    typing(chat, "upload_video")
    send_text(chat, f"🎬 Flow Video বানাচ্ছি — Gemini Omni Flash... "
              f"({cost} ক্রেডিট কাটা হয়েছে, বাকি {bal})")
    task = FLOW_MODES[st["mode"]][1]
    if imgs and st["mode"] == "text": task = "image_to_video"
    if len(imgs) >= 2 and st["mode"] in ("image", "frames"): task = "image_to_video"
    full_prompt = (prompt or "Animate this scene cinematically with natural motion and sound.")
    if imgs:
        full_prompt += (". Keep every person/character/object exactly the same as in the "
                        "reference image(s): same face, identity, clothes and colours; "
                        "do not change or swap any face.")
    vid = None; engine = ""
    if _gemini_ready("video"):
        try:
            mime_imgs = [("image/png" if d[:8] == b"\x89PNG\r\n\x1a\n" else "image/jpeg")
                         for d in imgs[:6]]
            data, _mime, iid = _gemini().video(
                full_prompt, images=list(zip(imgs[:6], mime_imgs)),
                video_data=video_data, task=task, duration=st["duration"],
                aspect_ratio=st["aspect"], resolution=st["resolution"],
                previous_interaction_id=(st.get("last_interaction") or None)
                if st["mode"] in ("edit", "extend") and not video_data else None)
            if data and len(data) > 10000:
                vid = data; engine = "Gemini Omni 1.2 Flash"
                if iid: flow_set(chat, last_interaction=iid)
            else:
                log.warning("omni video: no video returned")
        except Exception as e:
            _gemini_failed("video", e)
            log.warning("omni video unavailable, fallback: %s", e)
    if vid is None and video_data and not imgs:
        bal = flow_refund(chat, cost)
        send_text(chat, "⚠️ এখন Gemini Omni দিয়ে ভিডিও এডিট/extend করা গেল না "
                  "(API ব্যালেন্স/লিমিট হতে পারে)।\n"
                  f"🎟️ {cost} ক্রেডিট পুরোটা ফেরত — ব্যালেন্স: {bal} ক্রেডিট।",
                  reply_markup=flow_studio_keyboard(chat))
        return False
    if vid is None:
        try:
            flow_info = {}
            img = imgs[0] if imgs else image_from_text(
                prompt, get_font_pref(chat), get_image_pref(chat),
                info=flow_info, chat=chat)
            local_card = False
            if not img:
                # Omni paid-tier + Nano Banana quota both exhausted:
                # still deliver a video (local scene card + camera
                # motion), honestly labelled — never just an error.
                img = _local_poster(prompt or "Mahadi Ai Flow Video",
                                    get_font_pref(chat))
                local_card = True
            cap = prompt if prompt and re.search(r"[\u0980-\u09FF]", prompt) else None
            vid = ken_burns(img, seconds=min(10, st["duration"]), caption=cap,
                            font_name=get_font_pref(chat))
            engine = ("বিকল্প: লোকাল সিন কার্ড + ক্যামেরা মুভমেন্ট "
                      "(Omni paid লিমিট + Nano Banana কোটা শেষ; চরিত্র নড়ে না)"
                      if local_card else
                      "বিকল্প: Nano Banana + ক্যামেরা মুভমেন্ট (Omni paid লিমিটে ছিল)")
        except Exception as e:
            log.warning("flow fallback failed: %s", e)
            bal = flow_refund(chat, cost)
            send_text(chat, "⚠️ Flow Video বানাতে সমস্যা হলো।\n"
                      f"🎟️ {cost} ক্রেডিট পুরোটা ফেরত — ব্যালেন্স: {bal} ক্রেডিট।",
                      reply_markup=flow_studio_keyboard(chat))
            return False
    caption = safe_truncate(prompt, 140) if prompt else "🎬 Flow Video"
    caption += f"\n🎬 {engine}\n🎟️ -{cost} ক্রেডিট • বাকি {bal} ক্রেডিট"
    w, h = (720, 1280) if st["aspect"] == "9:16" else (1280, 720)
    api("sendVideo", {"chat_id": chat, "supports_streaming": "true", "width": w,
                      "height": h, "caption": caption},
        files={"video": ("mahadi-ai-flow-video.mp4", vid, "video/mp4")})
    flow_jobs.pop(chat, None)
    send_text(chat, "✅ Flow Video হয়ে গেছে। আবার বানাতে শুধু নতুন বর্ণনা লেখো, "
              "অথবা Edit/Extend বেছে আগেরটাই বদলাও/বাড়াও।",
              reply_markup=flow_studio_keyboard(chat))
    pending_action[chat] = ("flowvideo", time.time())
    return True

def send_grok_video(chat, prompt="", image_data=None):
    """Grok Imagine video via xAI API (paid, ~$0.05/sec 480p).
    Needs XAI_API_KEY in Render env (Mahadi pastes himself; no key
    was created yet). Flow credits, refunded on any failure."""
    if not feature_on("video"):
        return send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।")
    st = flow_settings(chat); cost = flow_cost(chat)
    if not grok_video_ready():
        send_text(chat, "🚀 Grok ভিডিও অপশন তৈরি আছে, কিন্তু এখনো চালু হয়নি।\n"
                  "কারণ: xAI Grok API key বসানো নেই (Free অ্যাকাউন্টে key তৈরি হয়নি, "
                  "আর Grok ভিডিও paid API — প্রতি সেকেন্ডে প্রায় $0.05)।\n"
                  "চালু করতে: console.x.ai-তে API key বানিয়ে Render Environment-এ "
                  "XAI_API_KEY নামে নিজে বসাতে হবে (key চ্যাটে দেবে না)। "
                  "ততদিন Flow/Vids ভিডিও ব্যবহার করো।",
                  reply_markup=flow_studio_keyboard(chat))
        pending_action[chat] = ("grokvideo", time.time())
        return False
    ok, bal = flow_spend(chat, cost)
    if not ok:
        send_text(chat, f"🎟️ ক্রেডিট কম! আছে {bal}, লাগবে {cost}। 🎁 /claim দিয়ে আজকের ফ্রি ক্রেডিট নাও।",
                  reply_markup=flow_studio_keyboard(chat))
        pending_action[chat] = ("grokvideo", time.time()); return False
    typing(chat, "upload_video")
    send_text(chat, f"🚀 Grok Imagine দিয়ে ভিডিও বানাচ্ছি... কয়েক মিনিট লাগতে পারে। "
              f"({cost} ক্রেডিট কাটা হয়েছে, বাকি {bal})")
    full = prompt or "Animate this scene cinematically with natural motion and sound."
    if image_data:
        full += (". Keep every person/character exactly the same as in the "
                 "image: same face, identity, clothes and colours.")
    try:
        vid = _EnvXAI().video(full, image_bytes=image_data,
                              duration=min(15, st["duration"]),
                              aspect_ratio=st["aspect"],
                              resolution="720p" if st["resolution"] != "360p" else "480p")
        if not vid or len(vid) < 10000: raise RuntimeError("empty grok video")
    except Exception as e:
        bal = flow_refund(chat, cost)
        status = getattr(e, "status", None)
        why = ("xAI ব্যালেন্স/বিলিং শেষ বা key-তে অনুমতি নেই" if status in (401, 402, 403)
               else "Grok API লিমিট/সময় শেষ" if status in (429, 504)
               else "Grok API থেকে ভিডিও আসেনি")
        log.warning("grok video failed status=%s %s", status, e)
        send_text(chat, f"⚠️ Grok ভিডিও হলো না — {why}।\n"
                  f"🎟️ {cost} ক্রেডিট পুরোটা ফেরত — ব্যালেন্স: {bal} ক্রেডিট।",
                  reply_markup=flow_studio_keyboard(chat))
        pending_action[chat] = ("grokvideo", time.time()); return False
    caption = safe_truncate(prompt, 140) if prompt else "🚀 Grok ভিডিও"
    caption += f"\n🚀 Grok Imagine Video (xAI)\n🎟️ -{cost} ক্রেডিট • বাকি {bal} ক্রেডিট"
    w, h = (720, 1280) if st["aspect"] == "9:16" else (1280, 720)
    api("sendVideo", {"chat_id": chat, "supports_streaming": "true", "width": w,
                      "height": h, "caption": caption},
        files={"video": ("mahadi-ai-grok-video.mp4", vid, "video/mp4")})
    send_text(chat, "✅ Grok ভিডিও হয়ে গেছে। আবার বানাতে নতুন বর্ণনা লেখো, অথবা ছবি পাঠাও।",
              reply_markup=flow_studio_keyboard(chat))
    pending_action[chat] = ("grokvideo", time.time())
    return True


def frames_to_video(frames, sec=2.5, caption=None, font_name="galada"):
    if caption:
        fixed = []
        for data in frames:
            try: fixed.append(overlay_caption(data, caption, font_name))
            except Exception as e:
                log.warning("slideshow caption overlay %s", e); fixed.append(data)
        frames = fixed
    with tempfile.TemporaryDirectory() as d:
        for i, data in enumerate(frames):
            open(os.path.join(d, f"f{i:03d}.jpg"), "wb").write(data)
        out = os.path.join(d, "out.mp4")
        vf = ("scale=720:1280:force_original_aspect_ratio=increase:flags=bilinear,crop=720:1280,"
              "eq=saturation=1.18:contrast=1.06,fps=24,format=yuv420p")
        ffmpeg(["-framerate", f"1/{sec}", "-i", os.path.join(d, "f%03d.jpg"), "-vf", vf,
                "-c:v", "libx264", "-preset", "veryfast", "-crf", "23",
                "-movflags", "+faststart", out])
        return open(out, "rb").read()

# ---------- Google Vids-style scene videos (Mahadi, 28 Dec 2026) ----------
# Mahadi asked for a "Google Beats" (= Google Vids) option making
# 20 videos a day from Google Vids. Honest limit: the bot has no
# Google Vids account/API access, so it cannot generate inside
# Google Vids or promise Google's quota. Instead it builds a
# Vids-STYLE scene video itself: topic -> scenes (Gemini or local
# fallback) -> animated scene cards (camera zoom, text pops) +
# Bangla voiceover, one downloadable MP4. Bot-internal daily cap:
# 20 successful videos per user per Dhaka day; 12 feature credits
# each (refunded + daily slot returned on failure). Scene cards
# with camera motion, NOT Veo character motion - labelled as such.
VIDS_DAILY_LIMIT = 20
VIDS_MAX_SCENES = 8
VIDS_USAGE_FILE = os.path.join(DATA_DIR, "vids_usage.json")
_vids_lock = threading.Lock()
def _vids_used(chat):
    d = _loadj(VIDS_USAGE_FILE, {})
    rec = (d.get(str(chat)) or {}) if isinstance(d, dict) else {}
    return int(rec.get("count", 0) or 0) if rec.get("date") == _flow_today() else 0
def vids_remaining(chat):
    return max(0, VIDS_DAILY_LIMIT - _vids_used(chat))
def _vids_reserve(chat):
    """(ok, used_after). Admin exempt from the cap (owner)."""
    with _vids_lock:
        d = _loadj(VIDS_USAGE_FILE, {})
        if not isinstance(d, dict): d = {}
        rec = d.get(str(chat)) or {}
        if rec.get("date") != _flow_today():
            rec = {"date": _flow_today(), "count": 0, "total": int(rec.get("total", 0) or 0)}
        if rec["count"] >= VIDS_DAILY_LIMIT and not is_admin(chat):
            d[str(chat)] = rec
            json.dump(d, open(VIDS_USAGE_FILE, "w"), ensure_ascii=False)
            return (False, rec["count"])
        rec["count"] += 1; rec["total"] = int(rec.get("total", 0) or 0) + 1
        d[str(chat)] = rec
        json.dump(d, open(VIDS_USAGE_FILE, "w"), ensure_ascii=False)
        return (True, rec["count"])
def _vids_release(chat):
    with _vids_lock:
        d = _loadj(VIDS_USAGE_FILE, {})
        if not isinstance(d, dict): return
        rec = d.get(str(chat)) or {}
        if rec.get("date") == _flow_today() and rec.get("count"):
            rec["count"] -= 1; d[str(chat)] = rec
            json.dump(d, open(VIDS_USAGE_FILE, "w"), ensure_ascii=False)
VIDS_SETTINGS_FILE = os.path.join(DATA_DIR, "vids_settings.json")
def vids_settings(chat):
    d = _loadj(VIDS_SETTINGS_FILE, {})
    rec = d.get(str(chat)) if isinstance(d, dict) else None
    out = {"scenes": 6, "voice": True, "music": True, "text": True}
    if isinstance(rec, dict): out.update(rec)
    out["scenes"] = max(3, min(VIDS_MAX_SCENES, int(out.get("scenes") or 6)))
    for k in ("voice", "music", "text"): out[k] = bool(out.get(k, True))
    return out
def vids_set(chat, **kw):
    d = _loadj(VIDS_SETTINGS_FILE, {})
    if not isinstance(d, dict): d = {}
    rec = vids_settings(chat); rec.update(kw); d[str(chat)] = rec
    json.dump(d, open(VIDS_SETTINGS_FILE, "w"), ensure_ascii=False)
    return rec
def vids_keyboard(chat):
    st = vids_settings(chat)
    on = lambda b: "✅ চালু" if b else "❌ বন্ধ"
    return {"inline_keyboard": [
        [{"text": f"🎬 সিন: {_bn_num(st['scenes'])}টা", "callback_data": "vidsset:scenes"},
         {"text": f"🔊 ভয়েস: {on(st['voice'])}", "callback_data": "vidsset:voice"}],
        [{"text": f"🎵 মিউজিক: {on(st['music'])}", "callback_data": "vidsset:music"},
         {"text": f"✍️ টেক্সট: {on(st['text'])}", "callback_data": "vidsset:text"}],
        [{"text": "🎬 Flow Video", "callback_data": "act:flowvideo"},
         {"text": "🌐 সব ফিচার", "callback_data": "menu"},
         {"text": "❌ বাতিল", "callback_data": "act:cancel"}]]}
def send_vids_menu(chat):
    left = vids_remaining(chat); st = vids_settings(chat)
    send_text(chat, "🎞 Vids ভিডিও — Google Vids-স্টাইল সিন ভিডিও\n"
              f"📅 আজ বাকি: {_bn_num(left)}/{_bn_num(VIDS_DAILY_LIMIT)}টা  •  🎟️ খরচ: ১২ ক্রেডিট  •  ব্যালেন্স: {_bn_num(feature_balance(chat))}\n\n"
              "এখন শুধু বিষয় লেখো — যেমন: বাংলাদেশের নদী, মজার ওয়াজের গল্প, সৌরজগৎ।\n"
              "প্রম্পট দিলেই সাথে সাথে প্রথমে Veo-স্টাইল Gemini Omni দিয়ে আসল মোশনের ভিডিও বানানোর চেষ্টা করবো; Omni লিমিট/ব্যালেন্সে থাকলে বিষয়টাকে সিনে ভাগ করে সুন্দর কার্ড + বাংলা ভয়েসওভারের বিকল্প ভিডিও দেবো (ক্যাপশনে সৎভাবে লেখা থাকবে)।\n"
              "চাইলে নিজের সিনও দিতে পারো: সিন১ | সিন২ | সিন৩ (সর্বোচ্চ ৮ সিন)।\n"
              f"⚙️ অপশন: সিন {_bn_num(st['scenes'])}টা • ভয়েস {'চালু' if st['voice'] else 'বন্ধ'} • মিউজিক {'চালু' if st['music'] else 'বন্ধ'} • টেক্সট {'চালু' if st['text'] else 'বন্ধ'} — নিচের বাটনে বদলাও।\n\n"
              "⚠️ সৎ কথা: এটা Google Vids-এর ভিতর থেকে আসে না (বটের Google অ্যাকাউন্ট নেই) — "
              "বট নিজে Vids-স্টাইলে সিন সাজিয়ে বানায়। দিনে ২০টা বটের নিজের লিমিট, "
              "Google-এর কোটা নয়। Omni paid tier-এর: ব্যালেন্স/লিমিট শেষ থাকলে বিকল্প সিন কার্ডে ক্যামেরা মুভমেন্ট থাকবে, তখন Veo-র মতো চরিত্র নড়বে না।",
              reply_markup=vids_keyboard(chat))
    set_pending(chat, "vids", announce=False)
def _vids_scenes(topic, count=6):
    """[(title, narration)] - user scenes, Gemini, or local fallback."""
    parts = [x.strip() for x in re.split(r"[|\n]+", topic) if len(x.strip()) > 2]
    if len(parts) >= 2:
        return [(safe_truncate(x, 60), x) for x in parts[:max(3, min(VIDS_MAX_SCENES, count))]]
    out = ai_complete([{"role": "system", "content": "তুমি ভিডিও সিন লেখক। শুধু সিনের লাইন দাও, আর কিছু নয়।"},
                       {"role": "user", "content": f"বিষয়: {topic}\nঠিক {count}টা সিন লেখো। প্রতিটা লাইন এই ফরম্যাটে: সিনের শিরোনাম :: ভয়েসওভারের এক-দুই বাক্য। বাংলা, সহজ ও সুন্দর ভাষা, শেষ সিনে সুন্দর সমাপ্তি।"}])
    if out:
        out = proofread_bangla(out, request=topic, kind="vids") or out
        if _language_bad(out, "bn", "vids"):
            out = _salvage_language(out, "bn", "vids") or ""
    scenes = []
    for line in (out or "").splitlines():
        line = re.sub(r"^[-*•\d০-৯.)\s]+", "", line).strip()
        if "::" in line:
            t, n = [x.strip() for x in line.split("::", 1)]
            if t and n: scenes.append((safe_truncate(t, 60), safe_truncate(n, 220)))
    if len(scenes) >= 3:
        return scenes[:max(3, min(VIDS_MAX_SCENES, count))]
    t = safe_truncate(topic.strip(), 60)
    base = [(t, f"আজ আমরা জানবো {topic} নিয়ে মজার কিছু কথা।"),
            ("শুরুটা যেভাবে", f"{topic}র গল্পটা শুরু হয় একদম সাধারণভাবে, কিন্তু ভিতরে লুকিয়ে আছে চমক।"),
            ("আসল রহস্য", "একটু একটু করে সামনে আসতে থাকে আসল ঘটনা, আর সবাই অবাক হয়ে যায়।"),
            ("মজার মোড়", "ঠিক তখনই ঘটে এমন একটা মোড়, যা কেউ কল্পনাও করেনি।"),
            ("শেষ কথা", f"তাই {topic} শুধু একটা বিষয় নয়, এটা একটা সুন্দর অভিজ্ঞতা।"),
            ("ধন্যবাদ", "ভিডিওটা ভালো লাগলে ফলো করো, এমন আরও ভিডিও আসবে ইনশাআল্লাহ।")]
    return base[:max(3, min(VIDS_MAX_SCENES, count))] if count <= 6 else base + [
        ("আরও জানো", f"{topic} নিয়ে আরও জানতে চাইলে কমেন্টে লেখো।"),
        ("পরের ভিডিও", "পরের ভিডিওতে আরও মজার কিছু আসছে, সাথে থাকো।")][:count-6]
def _vids_scene_card(idx, total, title, narration, topic, show_text=True):
    import io as _io
    from PIL import Image, ImageDraw
    W, H = 1080, 1920
    palettes = [((3,105,161),(124,58,237)), ((190,24,93),(249,115,22)),
                ((4,120,87),(14,165,233)), ((109,40,217),(219,39,119)),
                ((180,83,9),(190,24,93)), ((2,132,199),(52,211,153)),
                ((126,34,206),(59,130,246)), ((185,28,28),(249,115,22))]
    top, bot = palettes[(idx - 1) % len(palettes)]
    img = Image.new("RGB", (W, H)); px = img.load()
    for y in range(H):
        f = y / H
        c = tuple(int(top[i] + (bot[i] - top[i]) * f) for i in range(3))
        for x in range(0, W, 4):
            for dx in range(4): px[x + dx, y] = c
    d = ImageDraw.Draw(img, "RGBA")
    rng = random.Random(hashlib.md5((topic + str(idx)).encode()).hexdigest())
    for _ in range(70):
        x, y, r = rng.randint(0, W), rng.randint(0, H), rng.randint(2, 30)
        d.ellipse([x-r, y-r, x+r, y+r], fill=(255,255,255,rng.randint(18,90)))
    d.ellipse([W-430, -220, W+220, 430], fill=(255,255,255,36))
    d.ellipse([-260, H-520, 390, H+130], fill=(0,0,0,44))
    # scene pill + progress dots
    d.rounded_rectangle([70, 90, 470, 190], radius=50, fill=(0,0,0,120))
    d.text((270, 140), f"সিন {_bn_num(idx)}/{_bn_num(total)}", font=_bangla_font(52, "hind"),
           fill=(255,255,255), anchor="mm", language="bn")
    for i in range(total):
        cx = W//2 + (i - (total-1)/2) * 56
        d.ellipse([cx-14, H-150, cx+14, H-122],
                  fill=(255,255,255,255) if i == idx-1 else (255,255,255,90))
    if not show_text:
        d.text((W//2, H//2), "🎞", font=_bangla_font(220, "hind"), fill=(255,255,255),
               anchor="mm", language="bn")
        d.text((W//2, H-235), "Mahadi Ai • Vids", font=_bangla_font(46, "galada"),
               fill=(255,230,160), anchor="mm", stroke_width=2, stroke_fill=(0,0,0), language="bn")
        buf = _io.BytesIO(); img.save(buf, "JPEG", quality=92)
        return buf.getvalue()
    # title (Galada) + narration (Hind), wrapped by shaped width
    size = 96
    while size > 44:
        lines = _wrap_caption(d, title, _bangla_font(size, "galada"), W-170)
        if len(lines) <= 3: break
        size -= 8
    y = 560
    for line in lines[:3]:
        d.text((W//2, y), line, font=_bangla_font(size, "galada"), fill=(255,255,255),
               anchor="mm", stroke_width=3, stroke_fill=(0,0,0), language="bn")
        y += int(size * 1.45)
    d.rounded_rectangle([W//2-90, y+6, W//2+90, y+18], radius=6, fill=(251,191,36,255))
    nsize = 54
    while nsize > 34:
        nlines = _wrap_caption(d, narration, _bangla_font(nsize, "hind"), W-220)
        if len(nlines) <= 6: break
        nsize -= 4
    box_h = int(nsize*1.55)*min(len(nlines),6) + 70
    y0 = max(y + 80, 1080)
    d.rounded_rectangle([80, y0, W-80, y0+box_h], radius=40, fill=(0,0,0,132))
    yy = y0 + 42 + int(nsize*0.75)
    for line in nlines[:6]:
        d.text((W//2, yy), line, font=_bangla_font(nsize, "hind"), fill=(255,255,255),
               anchor="mm", language="bn")
        yy += int(nsize * 1.55)
    d.text((W//2, H-235), "Mahadi Ai • Vids", font=_bangla_font(46, "galada"),
           fill=(255,230,160), anchor="mm", stroke_width=2, stroke_fill=(0,0,0), language="bn")
    buf = _io.BytesIO(); img.save(buf, "JPEG", quality=92)
    return buf.getvalue()
def _vids_render(chat, topic, scenes, opts=None):
    """Scene cards with zoom motion + voiceover -> MP4 bytes."""
    opts = opts or {"voice": True, "music": True, "text": True}
    sec = 3.2; total = sec * len(scenes)
    with tempfile.TemporaryDirectory() as d:
        inputs, filters = [], []
        for i, (t, n) in enumerate(scenes):
            fn = os.path.join(d, f"s{i}.jpg")
            open(fn, "wb").write(_vids_scene_card(i+1, len(scenes), t, n, topic, show_text=opts.get("text", True)))
            inputs += ["-loop", "1", "-t", str(sec), "-i", fn]
            frames = int(sec * 24)
            filters.append(f"[{i}:v]scale=864:1536:flags=bilinear,zoompan=z='1+0.12*on/{frames}':"
                           f"d={frames}:x='iw/2-(iw/zoom/2)':y='ih/2-(ih/zoom/2)':"
                           f"s=720x1280:fps=24,format=yuv420p[v{i}]")
        filters.append("".join(f"[v{i}]" for i in range(len(scenes)))
                       + f"concat=n={len(scenes)}:v=1:a=0[vout]")
        voice = os.path.join(d, "voice.mp3"); have_voice = False
        if opts.get("voice", True):
            try:
                narration = " ".join(n for _t, n in scenes)[:600]
                open(voice, "wb").write(tts(narration, get_voice_model(chat)))
                have_voice = os.path.getsize(voice) > 3000
            except Exception as e:
                log.warning("vids tts failed: %s", e)
        music = os.path.join(d, "music.wav"); have_music = False
        if opts.get("music", True):
            try:
                import wave as _wave, struct as _struct, math as _math
                sr = 22050; chords = [(261.6,329.6,392.0),(220.0,261.6,329.6),
                                      (174.6,220.0,261.6),(196.0,246.9,293.7)]
                with _wave.open(music, "wb") as wf:
                    wf.setnchannels(1); wf.setsampwidth(2); wf.setframerate(sr)
                    frames = []
                    for i in range(int(sr * total)):
                        tsec = i / sr
                        chord = chords[int(tsec // 2.4) % len(chords)]
                        fade = min(1.0, tsec / 0.8, max(0.0, (total - tsec) / 1.2))
                        val = sum(_math.sin(2*_math.pi*f*tsec) for f in chord) / len(chord)
                        val += 0.35 * _math.sin(2*_math.pi*chord[0]/2*tsec)
                        frames.append(_struct.pack("<h", int(9000 * fade * val)))
                    wf.writeframes(b"".join(frames))
                have_music = os.path.getsize(music) > 3000
            except Exception as e:
                log.warning("vids music failed: %s", e)
        out = os.path.join(d, "out.mp4")
        audio_inputs = (["-i", voice] if have_voice else []) + (["-i", music] if have_music else [])
        if have_voice and have_music:
            filters.append(f"[{len(scenes)}:a]apad,volume=1.0[va];"
                           f"[{len(scenes)+1}:a]volume=0.22[ma];"
                           "[va][ma]amix=inputs=2:duration=first[aout]")
        elif have_voice:
            filters.append(f"[{len(scenes)}:a]apad[aout]")
        elif have_music:
            filters.append(f"[{len(scenes)}:a]apad[aout]")
        args = inputs + audio_inputs + [
            "-filter_complex", ";".join(filters), "-map", "[vout]"]
        if have_voice or have_music:
            args += ["-map", "[aout]", "-shortest"]
        args += ["-t", str(total), "-c:v", "libx264", "-preset", "veryfast",
                 "-crf", "23", "-c:a", "aac", "-movflags",
                 "+faststart", out]
        ffmpeg(args)
        return open(out, "rb").read(), have_voice, have_music
def _vids_parse_opts(chat, topic):
    """App/bot options prefix: scenes=6 voice=on music=off text=on"""
    opts = vids_settings(chat)
    m = re.match(r"^(?:scenes=(\d+)\s+)?(?:voice=(on|off)\s+)?(?:music=(on|off)\s+)?(?:text=(on|off)\s+)?(.+)$",
                 topic.strip(), re.I | re.S)
    if m and any(m.groups()[:4]):
        if m.group(1): opts["scenes"] = max(3, min(VIDS_MAX_SCENES, int(m.group(1))))
        for i, k in enumerate(("voice", "music", "text"), start=2):
            if m.group(i): opts[k] = m.group(i).lower() == "on"
        topic = m.group(5).strip()
    return topic, opts
def send_vids_video(chat, topic):
    topic, vopts = _vids_parse_opts(chat, topic)
    if not feature_on("vids"):
        feature_refund(chat, "vids")
        return send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।")
    ok, used = _vids_reserve(chat)
    if not ok:
        feature_refund(chat, "vids")
        send_text(chat, f"📅 আজকের Vids লিমিট শেষ — দিনে সর্বোচ্চ {_bn_num(VIDS_DAILY_LIMIT)}টা ভিডিও। "
                        "🎟️ ১২ ক্রেডিট ফেরত দেওয়া হয়েছে। কাল আবার ২০টা বানাতে পারবে ইনশাআল্লাহ।",
                  reply_markup=action_keyboard("vids"))
        pending_action[chat] = ("vids", time.time()); return
    typing(chat, "upload_video")
    send_text(chat, f"🎞 Vids ভিডিও বানাচ্ছি — প্রথমে Veo-স্টাইল Gemini Omni দিয়ে চেষ্টা করছি... "
                    f"(আজ {_bn_num(used)}/{_bn_num(VIDS_DAILY_LIMIT)}, 🎟️ ১২ ক্রেডিট)")
    scenes = []; have_voice = False; have_music = False; engine = ""
    vid = None
    # Prompt -> immediate Veo-style generation via Flow/Omni when
    # available (paid-tier API; may 429/no balance). Honest fallback
    # below: Vids-style scene cards + voiceover, labelled as such.
    if _gemini_ready("video"):
        try:
            st = flow_settings(chat)
            full = (topic + ". Cinematic vertical video, natural character motion, "
                    "rich modern look, "
                    + ("clear Bangla dialogue/voiceover, " if vopts["voice"] else "no dialogue, ")
                    + ("soft background music, " if vopts["music"] else "no background music, ")
                    + "no text overlay, no watermark.")
            data, _mime, iid = _gemini().video(
                full, images=[], video_data=None, task="text_to_video",
                duration=min(10, st["duration"]), aspect_ratio=st["aspect"],
                resolution=st["resolution"], previous_interaction_id=None)
            if data and len(data) > 10000:
                vid = data; engine = "Gemini Omni 1.2 Flash (Veo-স্টাইল আসল মোশন)"
                if iid: flow_set(chat, last_interaction=iid)
            else:
                log.warning("vids omni: no video returned")
        except Exception as e:
            _gemini_failed("video", e)
            log.warning("vids omni unavailable, scene fallback: %s", e)
    try:
        if vid is None:
            scenes = _vids_scenes(topic, vopts["scenes"])
            vid, have_voice, have_music = _vids_render(chat, topic, scenes, vopts)
            engine = "বিকল্প: Vids-স্টাইল সিন কার্ড + ভয়েসওভার (Omni লিমিট/ব্যালেন্সে ছিল)"
        if not vid or len(vid) < 10000: raise ValueError("empty render")
    except Exception as e:
        log.warning("vids render failed: %s", e)
        _vids_release(chat); feature_refund(chat, "vids")
        send_text(chat, "⚠️ Vids ভিডিওটা বানাতে সমস্যা হলো। 🎟️ ১২ ক্রেডিট আর আজকের স্লট দুটোই ফেরত — আবার বিষয়টা লেখো।",
                  reply_markup=action_keyboard("vids"))
        pending_action[chat] = ("vids", time.time()); return
    scene_text = "\n".join(f"{_bn_num(i+1)}. {t}" for i, (t, _n) in enumerate(scenes))
    cap = (f"🎞 {safe_truncate(topic, 100)}\n🎬 {engine}"
           + (f"\nসিন: {_bn_num(len(scenes))}টা"
              + (" • ভয়েসওভার" if have_voice else " • ভয়েস বন্ধ/হয়নি")
              + (" • মিউজিক" if have_music else " • মিউজিক বন্ধ/হয়নি")
              + (" • টেক্সট" if vopts["text"] else " • টেক্সট বন্ধ") if scenes else "")
           + f"\n📅 আজ বাকি {_bn_num(vids_remaining(chat))}/{_bn_num(VIDS_DAILY_LIMIT)}টা Vids ভিডিও"
           + "\n⚠️ Google Vids-স্টাইল ভিডিও (বটের তৈরি, Google Vids থেকে নয়)")
    api("sendVideo", {"chat_id": chat, "supports_streaming": "true", "width": 1080,
                      "height": 1920, "caption": safe_truncate(cap, 900)},
        files={"video": ("mahadi-ai-vids.mp4", vid, "video/mp4")})
    api("sendDocument", {"chat_id": chat, "caption": "📥 ফুল কোয়ালিটি Vids ভিডিও"},
        files={"document": ("mahadi-ai-vids.mp4", vid, "video/mp4")})
    send_text(chat, (("🎬 সিনের তালিকা:\n" + scene_text + "\n\n") if scenes else "")
              + "আবার বানাতে শুধু নতুন প্রম্পট/বিষয় লেখো — সাথে সাথে ভিডিও বানাবো, কমান্ড লাগবে না।",
              reply_markup=action_keyboard("vids"))
    pending_action[chat] = ("vids", time.time())

# ---------- extra features ----------
def _bn_digits(s):
    return str(s).translate(str.maketrans("0123456789", "০১২৩৪৫৬৭৮৯"))

def local_task(kind, arg):
    """Useful local generators for every AI task, so a task command
    always delivers something real — never a 'busy' message."""
    topic = (arg or "বাংলাদেশ").strip()
    kind = (kind or "").lstrip("/")
    if kind == "title":
        return "\n".join([
            f"১. {topic} — যা আগে কখনো দেখোনি! 😲",
            f"২. {topic} নিয়ে অবাক করা সত্য!",
            f"৩. সবাই {topic} নিয়ে যা বলছে, আসল ঘটনা এই!",
            f"৪. {topic} — শেষ পর্যন্ত দেখো, চমক আছে! 🔥",
            f"৫. {topic}: গল্পটা শুনলেই বুঝবে, কেন সবাই অবাক!",
        ])
    if kind == "hashtag":
        words = [re.sub(r"[^\w\u0980-\u09FF]", "", w) for w in topic.split()]
        tags = ["#" + w for w in words if len(w) > 1]
        tags += ["#মজারভিডিও", "#বাংলাকার্টুন", "#হাসিরআড্ডা", "#FunnyVideo",
                 "#BanglaVideo", "#ViralVideo", "#Shorts", "#Bangladesh",
                 "#Trending", "#Comedy", "#BanglaComedy", "#FYP"]
        return " ".join(list(dict.fromkeys(tags))[:15])
    if kind == "caption":
        return (local_task("title", topic).split("\n")[0].split(". ", 1)[-1]
                + "\n\n" + local_task("hashtag", topic))
    if kind == "script":
        return (f"🎬 {topic} — ৬০ সেকেন্ডের স্ক্রিপ্ট\n\n"
                f"[০–৫ সেকেন্ড, হুক] জানো কি, {topic} নিয়ে এমন একটা ঘটনা ঘটেছে, যা শুনলে তুমি অবাক হয়ে যাবে!\n"
                f"[৫–২০ সেকেন্ড] গল্পটা শুরু হয় একদম সাধারণভাবে। সবাই ভেবেছিল, এ আর এমন কী। কিন্তু ঠিক তখনই ঘটে আসল মোড়।\n"
                f"[২০–৪০ সেকেন্ড] একে একে সামনে আসতে থাকে {topic}র আসল রহস্য। যারা দেখছিল, তাদের চোখ কপালে উঠে যায়!\n"
                f"[৪০–৫৫ সেকেন্ড] শেষে যা হলো, সেটা কেউ কল্পনাও করেনি। হাসি আর অবাক — দুটোই একসাথে!\n"
                f"[৫৫–৬০ সেকেন্ড, শেষ] এমন আরও মজার ভিডিও পেতে ফলো করো, আর কমেন্টে বলো তোমার কেমন লাগলো!")
    if kind == "story":
        return (f"📖 {topic} — এক অদম্য মনের গল্প\n\n"
                f"নদীর ধারের ছোট্ট এক গ্রামে থাকত রাহিম। ভোরের আলো ফুটতেই সে মাঠের দিকে তাকিয়ে ভাবত, "
                f"একদিন {topic} নিয়ে সে এমন কিছু করবে, যা সবাইকে অবাক করে দেবে। কিন্তু গ্রামের মানুষ হাসত। "
                f"কেউ বলত, \"এসব আমাদের মতো গরিবের জন্য নয়।\" রাহিম শুধু মুচকি হেসে বলত, \"চেষ্টা না করলে জানব কীভাবে?\"\n\n"
                f"দিনের পর দিন সে পরিশ্রম করে গেল। অনেকবার ব্যর্থ হলো, অনেক রাত কাঁদলও। তবু ভোর হলেই আবার উঠে দাঁড়াত। "
                f"মা বলতেন, \"বাবা, আল্লাহ পরিশ্রমীর সাথে আছেন।\" সেই কথাটাই ছিল তার সবচেয়ে বড় শক্তি।\n\n"
                f"তারপর একদিন সত্যিই সেই মুহূর্ত এলো — {topic} নিয়ে রাহিমের স্বপ্ন পূরণ হলো। যারা একদিন হেসেছিল, "
                f"তারাই আজ অবাক চোখে তাকিয়ে রইল। রাহিম আকাশের দিকে তাকিয়ে বলল, \"আলহামদুলিল্লাহ!\"\n\n"
                f"শিক্ষা: হাল না ছেড়ে ধৈর্য আর পরিশ্রম করলে অসম্ভবও একদিন সম্ভব হয়, ইনশাআল্লাহ।")
    if kind == "study":
        ans = wiki_answer(topic)
        body = (ans + "\n\n" if ans else "")
        return (f"📚 {topic} — সহজ করে বুঝি\n\n{body}"
                f"মনে রাখার উপায়:\n"
                f"১) {topic}র মূল কথাটা এক লাইনে নিজের ভাষায় লেখো।\n"
                f"২) তারপর উদাহরণ দিয়ে ভাবো — বাস্তব জীবনে এটা কোথায় দেখা যায়?\n"
                f"৩) শেষে নিজেকে প্রশ্ন করো, উত্তর দিতে পারলে পড়া হয়ে গেছে।\n\n"
                f"চাইলে /quiz {topic} দিয়ে নিজেকে যাচাই করে নাও।")
    if kind == "quiz":
        return (f"❓ {topic} নিয়ে কুইজ\n\n"
                f"১) {topic} সম্পর্কে সবচেয়ে গুরুত্বপূর্ণ বিষয় কোনটি?\n"
                f"ক) এর ইতিহাস  খ) এর ব্যবহার  গ) এর প্রভাব  ঘ) সবগুলোই\n\n"
                f"২) {topic} শিখতে সবচেয়ে ভালো উপায় কোনটি?\n"
                f"ক) মুখস্থ করা  খ) বুঝে পড়া  গ) এড়িয়ে যাওয়া  ঘ) শুধু দেখা\n\n"
                f"৩) {topic} নিয়ে আরও জানতে কী করা উচিত?\n"
                f"ক) প্রশ্ন করা  খ) চুপ থাকা  গ) ভুলে যাওয়া  ঘ) হাল ছেড়ে দেওয়া\n\n"
                f"উত্তর: ১) ঘ  ২) খ  ৩) ক\n"
                f"কয়টা ঠিক হলো, কমেন্টে বলো! 🎉")
    if kind == "prompt":
        low = topic.lower()
        is_video = any(w in low for w in ("ভিডিও", "video", "veo", "reel", "রিল"))
        is_image = any(w in low for w in ("ছবি", "image", "photo", "poster", "পোস্টার", "thumbnail", "থাম্বনেইল"))
        idea = re.sub(r"^(english|bangla|বাংলা|hindi|urdu|arabic)\s*[:：]\s*", "", topic, flags=re.I).strip()
        if is_video:
            bn = (f"৯:১৬ vertical ভিডিও, ৮ সেকেন্ড: {idea}। সিনেমাটিক আলো, মসৃণ ক্যামেরা মুভমেন্ট (ধীরে push-in), "
                  "চরিত্রের স্বাভাবিক নড়াচড়া ও মুখের ভাব, বাস্তবসম্মত শব্দ, উজ্জ্বল রঙ, ultra detailed, 4K quality।")
            en = (f"Vertical 9:16 video, 8 seconds: {idea}. Cinematic lighting, smooth camera push-in, "
                  "natural character movement and facial expressions, realistic ambient sound, vibrant colors, ultra detailed, 4K quality.")
        elif is_image:
            bn = (f"{idea} — সিনেমাটিক আলো, সুন্দর কম্পোজিশন, উজ্জ্বল ও জীবন্ত রঙ, তীক্ষ্ণ ফোকাস, "
                  "ultra detailed, high quality, 9:16 aspect ratio, কোনো লেখা বা ওয়াটারমার্ক নয়।")
            en = (f"{idea} — cinematic lighting, beautiful composition, vibrant colors, sharp focus, "
                  "ultra detailed, high quality, 9:16 aspect ratio, no text, no watermark.")
        else:
            bn = (f"তুমি একজন অভিজ্ঞ লেখক। {idea} নিয়ে সুন্দর, আবেগঘন ও আকর্ষণীয় করে লেখো। "
                  "শুরুতে শক্তিশালী হুক, মাঝখানে সংলাপ ও মোড়, শেষে তৃপ্তিদায়ক সমাপ্তি দাও। ভাষা সহজ ও শুদ্ধ বাংলা।")
            en = (f"You are an expert writer. Write beautifully and emotionally about: {idea}. "
                  "Start with a strong hook, add dialogue and a twist in the middle, end with a satisfying conclusion.")
        return f"✨ তোমার Prompt তৈরি!\n\n🇧🇩 বাংলা:\n{bn}\n\n🇬🇧 English:\n{en}\n\n💡 Variation: স্টাইল বদলে '3D cartoon style' বা 'realistic photo style' যোগ করে দেখো।"
    if kind == "keyword":
        words=[re.sub(r"[^\w\u0980-\u09FF ]","",w).strip() for w in topic.split() if len(w.strip())>1]
        base=", ".join(words)
        kws=[topic, base, topic+" video", topic+" bangla", topic+" funny", "bangla comedy",
             "funny video bangladesh", "viral bangla video", "bangla cartoon", "hasir adda",
             "youtube shorts bangla", "trending bangla", "mojar video", "bangladesh comedy"]
        return "🔑 Keyword:\n"+", ".join(dict.fromkeys([k for k in kws if k.strip()]))
    if kind == "code":
        return ("💻 তোমার Code:\n\n"
                "# Mahadi Ai — "+topic+"\n"
                "def main():\n"
                "    print('আসসালামু আলাইকুম! "+topic.replace("'","")+"')\n\n"
                "if __name__ == '__main__':\n"
                "    main()\n\n"
                "▶️ চালাতে: python main.py")
    if kind == "deepsearch":
        ans = wiki_answer(topic)
        return (f"🔎 Deep Search: {topic}\n\n" + (ans + "\n\n" if ans else "") +
                "আরও বিস্তারিত জানতে নিচের Google/Wikipedia/YouTube লিংকে সোর্স দেখো।")
    if kind == "translate":
        return local_translate(topic)
    return local_reply(topic)

_PHRASES = {
    "i love bangladesh": "আমি বাংলাদেশকে ভালোবাসি",
    "how are you": "তুমি কেমন আছো?",
    "i am fine": "আমি ভালো আছি",
    "thank you": "তোমাকে ধন্যবাদ",
    "good morning": "শুভ সকাল",
    "good night": "শুভ রাত্রি",
    "what is your name": "তোমার নাম কী?",
    "আমি বাংলাদেশকে ভালোবাসি": "I love Bangladesh",
    "তুমি কেমন আছো": "How are you?",
    "আমি ভালো আছি": "I am fine",
    "তোমাকে ধন্যবাদ": "Thank you",
    "শুভ সকাল": "Good morning",
    "শুভ রাত্রি": "Good night",
    "তোমার নাম কী": "What is your name?",
}
_WORDS_EN_BN = {"i": "আমি", "you": "তুমি", "love": "ভালোবাসি", "bangladesh": "বাংলাদেশ",
    "good": "ভালো", "bad": "খারাপ", "beautiful": "সুন্দর", "friend": "বন্ধু", "book": "বই",
    "water": "পানি", "food": "খাবার", "school": "স্কুল", "home": "বাড়ি", "day": "দিন",
    "night": "রাত", "sun": "সূর্য", "moon": "চাঁদ", "river": "নদী", "village": "গ্রাম",
    "city": "শহর", "happy": "খুশি", "sad": "দুঃখিত", "big": "বড়", "small": "ছোট",
    "new": "নতুন", "old": "পুরনো", "today": "আজ", "tomorrow": "আগামীকাল", "please": "দয়া করে",
    "yes": "হ্যাঁ", "no": "না", "hello": "আসসালামু আলাইকুম", "thanks": "ধন্যবাদ"}

# Common phrases translated locally, so greetings work even if free APIs are limited
_PHRASES_MULTI = {
 "আসসালামু আলাইকুম": {"en":"Assalamu alaikum (peace be upon you)","hi":"अस्सलामु अलैकुम","ur":"السلام علیکم","ar":"السلام عليكم","es":"Assalamu alaikum (la paz sea contigo)","fr":"Assalamu alaikum (que la paix soit sur toi)"},
 "ধন্যবাদ": {"en":"Thank you","hi":"धन्यवाद","ur":"شکریہ","ar":"شكرا لك","es":"Gracias","fr":"Merci","de":"Danke","tr":"Teşekkürler"},
 "তুমি কেমন আছো": {"en":"How are you?","hi":"तुम कैसे हो?","ur":"تم کیسے ہو؟","ar":"كيف حالك؟","es":"¿Cómo estás?","fr":"Comment vas-tu ?"},
 "আমি ভালো আছি": {"en":"I am fine","hi":"मैं ठीक हूँ","ur":"میں ٹھیک ہوں","ar":"أنا بخير","es":"Estoy bien","fr":"Je vais bien"},
 "শুভ সকাল": {"en":"Good morning","hi":"सुप्रभात","ur":"صبح بخیر","ar":"صباح الخير","es":"Buenos días","fr":"Bonjour"},
 "শুভ রাত্রি": {"en":"Good night","hi":"शुभ रात्रि","ur":"شب بخیر","ar":"تصبح على خير","es":"Buenas noches","fr":"Bonne nuit"},
 "তোমার নাম কী": {"en":"What is your name?","hi":"तुम्हारा नाम क्या है?","ur":"تمہارا نام کیا ہے؟","ar":"ما اسمك؟","es":"¿Cómo te llamas?","fr":"Comment t'appelles-tu ?"},
 "আমি বাংলাদেশকে ভালোবাসি": {"en":"I love Bangladesh","hi":"मैं बांग्लादेश से प्यार करता हूँ","ur":"میں بنگلہ دیش سے محبت کرتا ہوں","ar":"أحب بنغلاديش","es":"Amo Bangladés","fr":"J'aime le Bangladesh"},
 "আল্লাহ হাফেজ": {"en":"Allah Hafiz (may Allah protect you)","hi":"अल्लाह हाफ़िज़","ur":"اللہ حافظ","ar":"في حفظ الله","es":"Allah Hafiz","fr":"Allah Hafiz"},
}

# ---------- Multi-language translate (Bangla <-> many languages, auto-detect) ----------
# code: (Bengali label, English name, aliases)
TRANSLATE_LANGS = {
 "bn": ("🇧🇩 বাংলা", "Bengali", ["bangla","bengali","বাংলা","bn"]),
 "en": ("🇬🇧 English", "English", ["english","ইংরেজি","en","eng"]),
 "hi": ("🇮🇳 হিন্দি", "Hindi", ["hindi","হিন্দি","hi"]),
 "ur": ("🇵🇰 উর্দু", "Urdu", ["urdu","উর্দু","ur"]),
 "ar": ("🇸🇦 আরবি", "Arabic", ["arabic","আরবি","ar","arab"]),
 "es": ("🇪🇸 স্প্যানিশ", "Spanish", ["spanish","স্প্যানিশ","es"]),
 "fr": ("🇫🇷 ফরাসি", "French", ["french","ফরাসি","fr"]),
 "de": ("🇩🇪 জার্মান", "German", ["german","জার্মান","de"]),
 "pt": ("🇵🇹 পর্তুগিজ", "Portuguese", ["portuguese","পর্তুগিজ","pt"]),
 "ru": ("🇷🇺 রুশ", "Russian", ["russian","রুশ","ru"]),
 "zh-CN": ("🇨🇳 চীনা", "Chinese", ["chinese","চীনা","zh","china"]),
 "ja": ("🇯🇵 জাপানি", "Japanese", ["japanese","জাপানি","ja","japan"]),
 "ko": ("🇰🇷 কোরিয়ান", "Korean", ["korean","কোরিয়ান","ko","korea"]),
 "tr": ("🇹🇷 তুর্কি", "Turkish", ["turkish","তুর্কি","tr"]),
 "id": ("🇮🇩 ইন্দোনেশীয়", "Indonesian", ["indonesian","ইন্দোনেশীয়","id","indo"]),
 "ms": ("🇲🇾 মালয়", "Malay", ["malay","মালয়","ms"]),
 "fa": ("🇮🇷 ফারসি", "Persian", ["persian","farsi","ফারসি","fa"]),
 "ps": ("🇦🇫 পশতু", "Pashto", ["pashto","পশতু","ps"]),
 "ne": ("🇳🇵 নেপালি", "Nepali", ["nepali","নেপালি","ne"]),
 "ta": ("🇮🇳 তামিল", "Tamil", ["tamil","তামিল","ta"]),
 "te": ("🇮🇳 তেলুগু", "Telugu", ["telugu","তেলুগু","te"]),
 "mr": ("🇮🇳 মারাঠি", "Marathi", ["marathi","মারাঠি","mr"]),
 "gu": ("🇮🇳 গুজরাটি", "Gujarati", ["gujarati","গুজরাটি","gu"]),
 "pa": ("🇮🇳 পাঞ্জাবি", "Punjabi", ["punjabi","পাঞ্জাবি","pa"]),
 "it": ("🇮🇹 ইতালীয়", "Italian", ["italian","ইতালীয়","it"]),
 "nl": ("🇳🇱 ডাচ", "Dutch", ["dutch","ডাচ","nl"]),
 "th": ("🇹🇭 থাই", "Thai", ["thai","থাই","th"]),
 "vi": ("🇻🇳 ভিয়েতনামি", "Vietnamese", ["vietnamese","ভিয়েতনামি","vi"]),
}
LANG_ALIASES = {a: code for code, (_, _, aliases) in TRANSLATE_LANGS.items() for a in aliases}
_translate_cache = {}
_translate_cooldown = {}  # provider -> epoch until which it is skipped (429)

def detect_lang(text):
    """Guess source language from script (fallback when provider gives none)."""
    t = text or ""
    for code, pat in [("bn", r"[\u0980-\u09FF]"), ("hi", r"[\u0900-\u097F]"),
                      ("ur", r"[\u0600-\u06FF]"), ("ru", r"[\u0400-\u04FF]"),
                      ("zh-CN", r"[\u4E00-\u9FFF]"), ("ja", r"[\u3040-\u30FF]"),
                      ("ko", r"[\uAC00-\uD7AF]"), ("th", r"[\u0E00-\u0E7F]"),
                      ("ta", r"[\u0B80-\u0BFF]"), ("te", r"[\u0C00-\u0C7F]"),
                      ("gu", r"[\u0A80-\u0AFF]"), ("pa", r"[\u0A00-\u0A7F]")]:
        if re.search(pat, t): return code
    return "en"

def translate_text(text, tl, sl="auto"):
    cache_key = (fix_text(text).strip(), tl, sl)
    if cache_key in _translate_cache:
        return _translate_cache[cache_key]
    out, detected = _translate_text_uncached(text, tl, sl)
    if out and out.strip() != fix_text(text).strip():
        _translate_cache[cache_key] = (out, detected)
    return out, detected

def _translate_text_uncached(text, tl, sl="auto"):
    """Translate text into tl, auto-detecting source. Returns (out, detected_code)."""
    text = fix_text(text).strip()
    if not text: return "", sl
    detected = detect_lang(text) if sl == "auto" else sl
    key = text.lower().strip("?.! ")
    if {detected, tl} == {"bn", "en"}:
        if key in _PHRASES: return _PHRASES[key], detected
        if text.strip("?.! ") in _PHRASES: return _PHRASES[text.strip("?.! ")], detected
    base = text.strip("?.! ")
    if base in _PHRASES_MULTI and tl in _PHRASES_MULTI[base]:
        return _PHRASES_MULTI[base][tl], detected
    if tl == "bn":
        for bn_text, variants in _PHRASES_MULTI.items():
            if base in variants.values():
                return bn_text, detected
    # Gemini FIRST (Mahadi 29 Dec 2026: Gemini API everywhere text is
    # written) — beautiful, correct translation; free endpoints below
    # are only fallback when Gemini is limited/unavailable.
    try:
        lang_name = TRANSLATE_LANGS.get(tl, (tl, tl, []))[1]
        out = ai_complete(
            [{"role": "system", "content": "You are an expert translator and proofreader. Output ONLY the translation, nothing else. Correct spelling, grammar and punctuation in the target language; one language/script only, never mixed gibberish."},
             {"role": "user", "content": f"Translate this text into {lang_name} beautifully and correctly. Only the translation:\n{text}"}],
            f"Translate into {lang_name}, only the translation: {text}")
        if out:
            out = clean_reply(fix_text(out)).strip().strip('"')
            _tgt = {"zh-CN": "zh"}.get(tl, tl)
            if out and out.lower() != text.lower() and not _language_bad(out, _tgt, "translate"):
                if tl == "bn":
                    out = proofread_bangla(out, request=text, kind="translate") or out
                return out, detected
    except Exception as e:
        log.warning("gemini translate %s", e)
    # Google translate free endpoint (sl=auto -> real auto-detect, d[2]=detected)
    try:
        if time.time() < _translate_cooldown.get("google", 0): raise RuntimeError("cooldown")
        u = ("https://translate.googleapis.com/translate_a/single?client=gtx"
             f"&sl={sl}&tl={tl}&dt=t&q=" + urllib.parse.quote(text))
        req = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0"})
        d = json.loads(urllib.request.urlopen(req, timeout=20).read())
        out = fix_text("".join(seg[0] for seg in d[0] if seg and seg[0]).strip())
        if len(d) > 2 and d[2]: detected = d[2]
        if out:
            if tl == "bn": out = proofread_bangla(out, request=text, kind="translate") or out
            return out, detected
    except Exception as e:
        if "429" in str(e): _translate_cooldown["google"] = time.time() + 600
        log.warning("gtranslate %s", e)
    # MyMemory free endpoint (needs explicit source)
    try:
        if time.time() < _translate_cooldown.get("mymemory", 0): raise RuntimeError("cooldown")
        src = detected if detected != tl else ("en" if tl == "bn" else "bn")
        u = ("https://api.mymemory.translated.net/get?q=" + urllib.parse.quote(text) +
             f"&langpair={src}|{tl}")
        d = json.loads(urllib.request.urlopen(u, timeout=20).read())
        out = fix_text((d.get("responseData") or {}).get("translatedText", "").strip())
        if out and "MYMEMORY WARNING" not in out:
            return out, detected
    except Exception as e:
        if "429" in str(e): _translate_cooldown["mymemory"] = time.time() + 600
        log.warning("mymemory %s", e)
    if detected == "en" and tl == "bn":
        gloss = " ".join(_WORDS_EN_BN.get(w.lower().strip(".,!?"), w) for w in text.split())
        if gloss != text: return gloss, detected
    return text, detected

def local_translate(text):
    """Old behaviour kept: Bengali <-> English, auto-detect."""
    tl = "en" if detect_lang(text) == "bn" else "bn"
    return translate_text(text, tl)[0]

def translate_keyboard(with_all=True):
    rows, row = [], []
    for code, (label, _, _) in TRANSLATE_LANGS.items():
        row.append({"text": label, "callback_data": "tr:" + code})
        if len(row) == 3: rows.append(row); row = []
    if row: rows.append(row)
    if with_all:
        rows.append([{"text": "🌍 সব প্রধান ভাষায়", "callback_data": "tr:all"}])
    return {"inline_keyboard": rows}

def send_translate_menu(chat, text=None):
    if text:
        pending_translate_text[chat] = text
        pending_translate_target.pop(chat, None); pending_login.pop(chat, None)
        head = f"🌐 অনুবাদ করবো:\n“{safe_truncate(text, 300)}”\n\nকোন ভাষায় অনুবাদ চাও? বাটনে চাপ দাও 👇"
    else:
        head = ("🌐 অনুবাদ — কোন ভাষায় চাও বেছে নাও, তারপর লেখা পাঠাও।\n"
                "বাংলা থেকে অন্য ভাষা, অন্য ভাষা থেকে বাংলা — ভাষা নিজে থেকে বুঝে নেবো (auto-detect)।\n\n"
                "সরাসরিও লিখতে পারো:\n/translate hindi আমি বাংলাদেশকে ভালোবাসি\n"
                "/translate আমি ভালো আছি  (তারপর ভাষা বেছে নাও)")
    return send_text(chat, head, reply_markup=translate_keyboard())

def send_translation(chat, text, tl):
    if not charge_feature(chat, "translate", cost=6 if tl == "all" else 2):
        return
    typing(chat)
    if tl == "all":
        lines = [f"🌐 “{safe_truncate(text, 200)}”"]
        for code in ["en", "hi", "ur", "ar", "es", "fr"]:
            out, _ = translate_text(text, code)
            lines.append(f"\n{TRANSLATE_LANGS[code][0]}:\n{out}")
        return send_text(chat, "\n".join(lines), reply_markup=translate_keyboard())
    out, detected = translate_text(text, tl)
    if out.strip() == text.strip() and detected != tl:
        return send_text(chat, "🌐 এই লেখাটার অনুবাদ এখন করা যাচ্ছে না। লেখাটা আরেকটু ছোট করে পাঠাও, "
                               "অথবা অন্য ভাষার বাটনে চাপ দাও।",
                         reply_markup=translate_keyboard())
    src_label = TRANSLATE_LANGS.get(detected, (detected, detected, []))[0]
    dst_label = TRANSLATE_LANGS[tl][0]
    body = (f"🌐 {src_label} → {dst_label}\n\n"
            f"<code>{html.escape(out)}</code>\n\n"
            "👆 অনুবাদে ট্যাপ করলেই কপি হবে। অন্য ভাষায় চাইলে নিচের বাটন চাপো 👇")
    kb = translate_keyboard()
    if out:
        kb["inline_keyboard"] = _copy_chunks(out) + kb["inline_keyboard"]
    pending_translate_text[chat] = text  # keep, so other language buttons work
    pending_action[chat] = ("translate", time.time())  # next prompt translates too
    return send_text(chat, body, reply_markup=kb, parse_mode="HTML")

def ai_task(prompt, fallback=None, kind=None, arg=None):
    """AI task (Gemini brain first): output in the language of the
    user's argument, one language only, strict gate at the end.
    Local generator / same-language fallback last. Never 'busy'."""
    target = detect_user_language(arg or "", default="bn")
    system = TASK_SYSTEM + " " + _lang_instruction(target, kind)
    full_prompt = prompt + "\n\n" + _lang_instruction(target, kind)
    msgs = [{"role": "system", "content": system},
            {"role": "user", "content": full_prompt}]
    out, source = ai_complete_src(msgs, system + "\n\n" + full_prompt,
                                  expert=(kind == "code"))
    if out and _language_bad(out, target, kind):
        out = _enforce_language(out, target, msgs, full_prompt, kind)
    # Quality gate: story/script too short -> one detailed rewrite,
    # still in the target language only.
    _min_words = {"story": 320, "script": 115}.get(kind, 0)
    if out and _min_words and len(out.split()) < _min_words:
        retry = ai_complete(
            [{"role": "system", "content": system},
             {"role": "user", "content": full_prompt +
              f"\n\nThe previous piece was only {len(out.split())} words, too short. "
              "Rewrite it complete and detailed (story 350-500 words with title and final lesson line; "
              "script 130-150 words), in the same single language only."}],
            None)
        if retry and not _language_bad(retry, target, kind) and len(retry.split()) > len(out.split()):
            out = retry
    if out and kind in ("story", "study", "script") and len(out) < 500 and target == "bn":
        retry = ai_complete(
            [{"role": "system", "content": system},
             {"role": "user", "content": full_prompt +
              "\n\nআগের লেখাটা খুব ছোট হয়ে গেছে। এবার পুরোপুরি বিস্তারিত, সুন্দর ও সম্পূর্ণ করে লেখো।"}],
            None)
        if retry and not _language_bad(retry, target, kind) and len(retry) > len(out):
            out = retry
    if out:
        if kind != "code":  # every feature: Gemini proofread gate
            # Gemini proofread in the same language: no spelling
            # mistake, command match, no foreign-script mixing.
            out = proofread_text(out, request=prompt, kind=kind, target=target) or out
        out = re.sub(r"^\s*(আসসালামু আলাইকুম|Assalamu alaikum|अस्सलामु अलैकुम|السلام عليكم)[!,।.]?\s*\n+", "", out)
        out = _enforce_language(out, target, msgs, full_prompt, kind)
        if out:
            return clean_reply(out)
    if target == "bn" and kind:
        local = clean_reply(local_task(kind, arg or ""))
        if kind != "code":
            local = proofread_bangla(local, request=prompt, kind=kind) or local
        local = _salvage_language(local, "bn", kind) or local
        if local and not _language_bad(local, "bn", kind):
            return local
    if fallback and "ব্যস্ত" not in fallback and not _language_bad(fallback, target, kind):
        return clean_reply(fallback)
    return _fallback_reply(target) if target != "bn" else clean_reply(local_reply(arg or prompt))

def weather(city):
    u = "https://wttr.in/" + urllib.parse.quote(city or "Dhaka") + "?format=j1"
    req = urllib.request.Request(u, headers={"User-Agent": "curl/8"})
    d = json.loads(urllib.request.urlopen(req, timeout=30).read())
    c = d["current_condition"][0]; area = city or "Dhaka"
    desc = c["weatherDesc"][0]["value"]
    desc = {"Sunny": "রৌদ্রোজ্জ্বল", "Clear": "পরিষ্কার আকাশ", "Partly cloudy": "আংশিক মেঘলা",
            "Cloudy": "মেঘলা", "Overcast": "ঘন মেঘলা", "Mist": "কুয়াশাচ্ছন্ন", "Fog": "ঘন কুয়াশা",
            "Patchy rain possible": "বিক্ষিপ্ত বৃষ্টি হতে পারে", "Light rain": "হালকা বৃষ্টি",
            "Moderate rain": "মাঝারি বৃষ্টি", "Heavy rain": "ভারী বৃষ্টি",
            "Light rain shower": "হালকা বৃষ্টির ঝাপটা", "Thundery outbreaks possible": "বজ্রবৃষ্টি হতে পারে",
            "Patchy light rain with thunder": "বজ্রসহ বিক্ষিপ্ত হালকা বৃষ্টি",
            "Moderate or heavy rain with thunder": "বজ্রসহ মাঝারি/ভারী বৃষ্টি"}.get(desc, desc)
    return (f"🌦 {area}-এর আবহাওয়া\n🌡 তাপমাত্রা: {c['temp_C']}°C (অনুভূত {c['FeelsLikeC']}°C)\n"
            f"☁️ {desc}\n💧 আর্দ্রতা: {c['humidity']}%\n💨 বাতাস: {c['windspeedKmph']} km/h")

def prayer(city):
    u = ("https://api.aladhan.com/v1/timingsByCity?city=" + urllib.parse.quote(city or "Dhaka") +
         "&country=Bangladesh&method=1")
    d = json.loads(urllib.request.urlopen(u, timeout=30).read())["data"]["timings"]
    names = {"Fajr": "ফজর", "Sunrise": "সূর্যোদয়", "Dhuhr": "যোহর", "Asr": "আসর", "Maghrib": "মাগরিব", "Isha": "এশা"}
    return "🕌 আজকের নামাজের সময় (" + (city or "Dhaka") + ")\n" + "\n".join(f"{v}: {d[k]}" for k, v in names.items())

def calc(expr):
    expr = expr.replace("×", "*").replace("÷", "/").replace("^", "**").replace(",", "")
    tree = ast.parse(expr, mode="eval")
    def ev(n):
        if isinstance(n, ast.Expression): return ev(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)): return n.value
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.UAdd, ast.USub)):
            v = ev(n.operand); return v if isinstance(n.op, ast.UAdd) else -v
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow)):
            a, b = ev(n.left), ev(n.right)
            return {ast.Add: a+b, ast.Sub: a-b, ast.Mult: a*b, ast.Div: a/b,
                    ast.FloorDiv: a//b, ast.Mod: a % b, ast.Pow: a**b}[type(n.op)]
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("sqrt", "abs", "round"):
            return {"sqrt": math.sqrt, "abs": abs, "round": round}[n.func.id](ev(n.args[0]))
        raise ValueError("bad")
    r = ev(tree)
    return f"🧮 {expr} = {r:g}" if isinstance(r, float) else f"🧮 {expr} = {r}"

def qr_image(text, center=None):
    """QR PNG. center=image bytes -> picture sits in the middle (logo QR).
    Honest limit: a QR cannot contain a big picture/video itself; it
    encodes a link/text, the picture is decoration in the centre."""
    ecc = "&ecc=H" if center else ""
    u = ("https://api.qrserver.com/v1/create-qr-code/?size=900x900&margin=20"
         + ecc + "&data=" + urllib.parse.quote(text))
    raw = urllib.request.urlopen(u, timeout=60).read()
    if not center:
        return raw
    try:
        import io as _io
        from PIL import Image, ImageDraw, ImageOps
        qr = Image.open(_io.BytesIO(raw)).convert("RGB")
        pic = Image.open(_io.BytesIO(center)).convert("RGB")
        side = int(qr.width * 0.22)
        pic = ImageOps.fit(pic, (side, side), method=Image.LANCZOS)
        mask = Image.new("L", (side, side), 0)
        ImageDraw.Draw(mask).rounded_rectangle([0, 0, side, side], radius=side // 5, fill=255)
        x = (qr.width - side) // 2; y = (qr.height - side) // 2
        pad = max(10, side // 14)
        ImageDraw.Draw(qr).rounded_rectangle(
            [x - pad, y - pad, x + side + pad, y + side + pad],
            radius=(side // 5) + pad, fill=(255, 255, 255))
        qr.paste(pic, (x, y), mask)
        out = _io.BytesIO(); qr.save(out, "PNG")
        return out.getvalue()
    except Exception as e:
        log.warning("qr center %s", e)
        return raw

def extract_link(text):
    m = re.search(r"(https?://\S+|t\.me/\S+|www\.\S+)", text or "")
    if not m: return None
    link = m.group(1).rstrip(").,।")
    return link if link.startswith("http") else "https://" + link

def send_qr(chat, data_text, center=None, note=""):
    if not charge_feature(chat, "qr"):
        return
    typing(chat, "upload_photo")
    cap = "🔳 QR কোড তৈরি!\n📎 স্ক্যান করলে খুলবে: " + data_text
    if note: cap += "\n" + note
    img = qr_image(data_text, center)
    api("sendPhoto", {"chat_id": chat, "caption": safe_truncate(cap, 900)},
        files={"photo": ("mahadi-ai-qr.png", img, "image/png")})
    api("sendDocument", {"chat_id": chat, "caption": "📥 ফুল কোয়ালিটি QR (900×900)"},
        files={"document": ("mahadi-ai-qr.png", img, "image/png")})

def _proofread_transcript(text):
    """Whisper transcript -> Gemini spelling correction, same words/
    meaning, beautiful Bangla. Falls back to fix_text on limit."""
    text = clean_reply(text or "")
    if not text or not re.search(r"[\u0980-\u09ff]", text):
        return text
    fixed = proofread_bangla(text, request="ভয়েস মেসেজের লেখা (transcript) — বানান ঠিক করো, কথা বদলাবে না", kind="transcript")
    return fixed or text

def transcribe_voice(data):
    """Voice message -> text: Groq whisper-large-v3-turbo (fast, bn)
    first, local faster-whisper tiny as fallback. Transcript then
    goes through Gemini proofread (spelling) before anyone sees it."""
    if time.time() >= _groq_cooldown_until:
        try:
            out = _groq().transcribe(data)
            if out and len(out.strip()) >= 2:
                return _proofread_transcript(out)
        except Exception as e:
            log.warning("groq transcribe failed, local fallback: %s", e)
    py = os.path.expanduser("~/workspace/.venv-transcribe/bin/python")
    if not os.path.exists(py): return None
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, "voice.ogg"); open(src, "wb").write(data)
        code = ("import subprocess,sys,numpy as np\n"
                "raw=subprocess.check_output(['ffmpeg','-v','error','-i',sys.argv[1],'-ar','16000','-ac','1','-f','f32le','-'])\n"
                "from faster_whisper import WhisperModel\n"
                "m=WhisperModel('tiny',device='cpu',compute_type='int8')\n"
                "segs,_=m.transcribe(np.frombuffer(raw,dtype=np.float32))\n"
                "print(' '.join(s.text.strip() for s in segs))\n")
        out = subprocess.run([py, "-c", code, src], capture_output=True, text=True, timeout=300)
        said = out.stdout.strip()
        return _proofread_transcript(said) if said else None

def set_reminder(chat, arg):
    arg = str(arg).translate(str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789")).strip()
    m = re.match(r"(\d+)\s*(m|min|minute|মিনিট|h|hour|ঘণ্টা)?\s+(.+)", arg, re.I | re.S)
    if not m:  # "ওষুধ খাও 5 মিনিট" word order too
        m2 = re.match(r"(.+?)\s+(\d+)\s*(m|min|minute|মিনিট|h|hour|ঘণ্টা)?(?:\s*পরে)?$", arg, re.I | re.S)
        if m2: m = type("M", (), {"group": lambda self, i, _m=m2: (_m.group(2), _m.group(3), _m.group(1))[i-1]})()
    if not m: return "এভাবে লেখো: 5 ওষুধ খাও  (5 = মিনিট; ঘণ্টা হলে 1h পড়তে বসো)"
    n, unit, what = int(m.group(1)), (m.group(2) or "m").lower(), m.group(3)
    secs = n * 3600 if unit in ("h", "hour", "ঘণ্টা") else n * 60
    if secs > 7 * 86400: return "সর্বোচ্চ ৭ দিন পর্যন্ত রিমাইন্ডার দেওয়া যায়।"
    def fire():
        time.sleep(secs)
        try: send_text(chat, f"⏰ রিমাইন্ডার: {what}")
        except Exception: pass
    threading.Thread(target=fire, daemon=True).start()
    when = datetime.datetime.now() + datetime.timedelta(seconds=secs)
    return f"✅ ঠিক আছে! {when:%I:%M %p}-এ মনে করিয়ে দেবো: {what}"

QUIZ_FALLBACK = ["❓ কুইজ: বাংলাদেশের জাতীয় ফল কোনটি?\nক) আম  খ) কাঁঠাল  গ) কলা  ঘ) লিচু\n\nউত্তর লেখো, আমি মিলিয়ে দেবো!",
 "❓ কুইজ: পানির রাসায়নিক সংকেত কোনটি?\nক) CO2  খ) O2  গ) H2O  ঘ) NaCl\n\nউত্তর লেখো!"]

# ---------- temp mail (Guerrilla Mail) ----------
TEMPMAIL_FILE=os.path.join(DATA_DIR,"tempmail.json")
def _gm(params):
    u="https://api.guerrillamail.com/ajax.php?"+urllib.parse.urlencode(params)
    req=urllib.request.Request(u,headers={"User-Agent":"Mozilla/5.0"})
    return json.loads(urllib.request.urlopen(req,timeout=30).read())
def _copy_button(label, value):
    # Telegram Bot API copy_text button: one tap copies value to clipboard.
    return {"text": label, "copy_text": {"text": safe_truncate(str(value), 256)}}
def _tempmail_keyboard(email, codes=()):
    rows=[[_copy_button("📋 Copy Email", email)]]
    # One copy button per distinct OTP/code (max 3), labelled with the code.
    for code in list(dict.fromkeys(codes))[:3]:
        rows.append([_copy_button(f"🔑 Copy OTP: {code}", code)])
    rows.append([{"text": "📥 Inbox / Refresh", "callback_data": "inbox"},
                 {"text": "🔄 New Mail", "callback_data": "tempmail"}])
    return {"inline_keyboard": rows}
def tempmail_new(chat):
    if not charge_feature(chat, "tempmail"):
        return
    a=_gm({"f":"get_email_address","lang":"en"})
    store=_loadj(TEMPMAIL_FILE,{}); store[str(chat)]={"email":a["email_addr"],"sid":a["sid_token"],"seq":0}
    json.dump(store,open(TEMPMAIL_FILE,"w"))
    email=a["email_addr"]
    text=("📧 তোমার Temp Mail তৈরি!\n\n"
          f"<code>{html.escape(email)}</code>\n"
          "👆 ইমেইলে ট্যাপ করলেই কপি হবে, অথবা নিচের <b>Copy Email</b> বাটন চাপো।\n\n"
          "এই ইমেইলটা যেকোনো জায়গায় ব্যবহার করো।\n"
          "মেইল/OTP এলে /inbox দাও, আমি দেখিয়ে দেবো।\n"
          "⚠️ মেইল ১ ঘণ্টা পর মুছে যাবে। নতুন চাইলে আবার /tempmail")
    return send_text(chat, text, reply_markup=_tempmail_keyboard(email), parse_mode="HTML")
def tempmail_inbox(chat):
    store=_loadj(TEMPMAIL_FILE,{}); rec=store.get(str(chat))
    if not rec:
        return send_text(chat, "আগে /tempmail দিয়ে ইমেইল বানাও।",
            reply_markup={"inline_keyboard":[[{"text":"📧 Temp Mail বানাও","callback_data":"tempmail"}]]})
    email=rec["email"]
    d=_gm({"f":"check_email","seq":0,"sid_token":rec["sid"]})
    msgs=[m for m in d.get("list",[]) if m.get("mail_from")!="no-reply@guerrillamail.com"]
    if not msgs:
        text=(f"📥 Inbox খালি\n\n📧 <code>{html.escape(email)}</code>\n"
              "👆 ইমেইলে ট্যাপ করলেই কপি হবে।\n"
              "এখনো কোনো মেইল আসেনি। একটু পরে আবার /inbox দাও।")
        return send_text(chat, text, reply_markup=_tempmail_keyboard(email), parse_mode="HTML")
    out=[f"📥 Inbox — <code>{html.escape(email)}</code> ({len(msgs)}টা মেইল)\n"]
    all_codes=[]
    for m in msgs[:5]:
        body=re.sub(r"<[^>]+>"," ",m.get("mail_body") or m.get("mail_excerpt") or "")
        body=re.sub(r"\s+"," ",body).strip()
        codes=list(dict.fromkeys(re.findall(r"\b\d{4,8}\b", (m.get("mail_subject","")+" "+body))))[:3]
        all_codes.extend(codes)
        out.append(f"✉️ From: {html.escape(str(m.get('mail_from','')))}\n📌 {html.escape(str(m.get('mail_subject','')))}")
        if codes:
            out.append("🔑 OTP/Code: "+", ".join(f"<code>{html.escape(c)}</code>" for c in codes)
                       +"\n👆 কোডে ট্যাপ করলেই কপি হবে, অথবা নিচের Copy OTP বাটন চাপো।")
        out.append(html.escape(body[:600])+"\n---")
    return send_text(chat, "\n".join(out), reply_markup=_tempmail_keyboard(email, all_codes), parse_mode="HTML")


# ---------- Official NID guide (link + steps only) ----------
# SAFETY: guide only. Never fetch an NID PDF and never ask for,
# collect, echo or store birth-registration / DOB / NID numbers.
# The user enters their own details only on the official portal.
NID_PORTAL_URL = "https://services.nidw.gov.bd/nid-pub"
NID_GUIDE_TEXT = (
 "🪪 অফিসিয়াল NID গাইড (নির্বাচন কমিশন)\n\n"
 "🌐 অফিসিয়াল ওয়েবসাইট: " + NID_PORTAL_URL + "\n"
 "নিচের বাটনে চাপ দিলেই অফিসিয়াল পোর্টাল খুলবে। ঠিকানা নিজে টাইপ করে যাচাই করো — "
 "একই রকম দেখতে ভুয়া সাইটে তথ্য দিও না।\n\n"
 "✅ যা যা লাগবে (শুধু অফিসিয়াল ওয়েবসাইটে নিজে দেবে):\n"
 "• তোমার নিজের NID নম্বর, অথবা কার্ড না পেয়ে থাকলে ভোটার রেজিস্ট্রেশন স্লিপের ফরম নম্বর\n"
 "• তোমার জন্ম তারিখ (অফিসিয়াল পোর্টালে)\n"
 "• বর্তমান ও স্থায়ী ঠিকানার তথ্য\n"
 "• নিজের মোবাইল নম্বর (SMS কোড আসবে — কোড কাউকে দেবে না)\n"
 "• NID Wallet অ্যাপ (ফেস ভেরিফিকেশনের জন্য, অফিসিয়াল অ্যাপ)\n\n"
 "📋 ধাপে ধাপে:\n"
 "১) অফিসিয়াল ওয়েবসাইটে যাও → ‘রেজিস্টার করুন’ / Register বেছে নাও।\n"
 "২) নিজের NID নম্বর অথবা স্লিপের ফরম নম্বর ও জন্ম তারিখ অফিসিয়াল পেজেই দাও, ক্যাপচা পূরণ করো।\n"
 "৩) বর্তমান ও স্থায়ী ঠিকানা দাও।\n"
 "৪) মোবাইলে আসা SMS কোড অফিসিয়াল পেজে বসাও।\n"
 "৫) NID Wallet অ্যাপ দিয়ে পর্দার QR কোড স্ক্যান করে ফেস ভেরিফিকেশন করো।\n"
 "৬) ইউজারনেম/পাসওয়ার্ড সেট করে লগইন করো → প্রোফাইলে ‘ডাউনলোড’ চাপলেই নিজের NID-র PDF কপি নামবে।\n\n"
 "⚠️ গুরুত্বপূর্ণ:\n"
 "• এই বট/অ্যাপে জন্ম নিবন্ধন নম্বর, জন্ম তারিখ, NID নম্বর, OTP বা পাসওয়ার্ড পাঠাবে না — আমি এগুলো নিই না, NID PDF-ও তুলে পাঠাই না।\n"
 "• নিজের তথ্য শুধু অফিসিয়াল ওয়েবসাইটেই দেবে। অন্য কেউ টাকা চাইলে দিও না — অনলাইন কপি ডাউনলোড অফিসিয়াল পোর্টালে ফ্রি।\n"
 "• সমস্যা হলে নির্বাচন কমিশনের হেল্পলাইন 105-এ কল করো, অথবা উপজেলা/থানা নির্বাচন অফিসে যাও।"
)
def nid_keyboard():
    return {"inline_keyboard": [
        [{"text": "🌐 অফিসিয়াল NID ওয়েবসাইট খোলো", "url": NID_PORTAL_URL}],
        [{"text": "💬 AI চ্যাট", "callback_data": "chat"},
         {"text": "🌐 সব ফিচার", "callback_data": "menu"}]]}
def send_nid_guide(chat):
    clear_pending(chat)
    return send_text(chat, NID_GUIDE_TEXT, reply_markup=nid_keyboard())
def _looks_nid_request(text):
    t = (text or "").lower()
    if re.search(r"nid|এনআইডি|জাতীয় পরিচয়|জাতীয় পরিচয়", t) and re.search(
            r"pdf|ডাউনলোড|download|তুল|তোল|গাইড|guide|কীভাবে|কিভাবে|কেমন করে|কার্ড|card|কপি", t):
        return True
    # Someone offering birth-registration + DOB to get an NID: steer to
    # the official guide instead of the AI; never use/store the numbers.
    if re.search(r"জন্ম নিবন্ধন|birth registration", t) and re.search(r"nid|এনআইডি|পরিচয়|pdf", t):
        return True
    return False


PRIVACY_TEXT = (
    "🛡️ Privacy Policy — Mahadi Ai\n"
    "শেষ আপডেট: ২৯ ডিসেম্বর ২০২৬\n\n"
    "১) যা নেওয়া হয়: বটে ঢুকতে লগইন লাগে না — Start চাপলেই ঢোকা যায়। "
    "Telegram ID/নাম/username, Start অবস্থা, রেফারেল, প্রোমো আর ক্রেডিট/টোকেন ব্যালেন্স। "
    "তুমি যে লেখা, ছবি, ভয়েস বা ফাইল পাঠাও তা শুধু ওই ফিচারের কাজে ব্যবহার হয়। "
    "অ্যাপ তোমার ফোনের localStorage-এ Start অবস্থা আর পয়েন্ট মনে রাখে।\n\n"
    "২) যা কখনো নেওয়া হয় না: NID নম্বর, জন্ম নিবন্ধন নম্বর, ব্যাংক/কার্ডের তথ্য — "
    "এগুলো বটে দেবে না। ছবি থেকে মুখ চিনে কারো অ্যাকাউন্ট খোঁজা হয় না। "
    "তোমার তথ্য কারো কাছে বিক্রি করা হয় না।\n\n"
    "৩) তথ্য কোথায় যায়: উত্তর/ছবি/ভিডিও বানাতে প্রম্পট Google Gemini-তে যায়; "
    "ভয়েস ফিচারে লেখা ভয়েস সার্ভিসে (ElevenLabs, চালু থাকলে) যেতে পারে; "
    "Temp Mail-এ Guerrilla Mail-এর অস্থায়ী ইমেইল হয় (প্রায় ১ ঘণ্টায় মুছে যায়)। "
    "অ্যাপ GitHub Pages / Render-এ হোস্ট করা। গোপন তথ্য প্রম্পটে দিও না।\n\n"
    "৪) টোকেন/ক্রেডিট শুধু বটের মজার হিসাব — টাকা বা ক্রিপ্টো নয়, তোলা যাবে না।\n\n"
    "৫) তোমার নিয়ন্ত্রণ: /reset দিলে চ্যাটের কথা ভুলে যাওয়া হয়; "
    "তথ্য মুছতে চাইলে চ্যানেলে জানাও: https://t.me/mahadiai001\n"
    "⚠️ পাসওয়ার্ড আর OTP কাউকে দেবে না, চ্যাটেও পাঠাবে না।\n\n"
    "৬) কম বয়সী হলে অভিভাবকের অনুমতি নিয়ে ব্যবহার করো।\n"
    "৭) নীতিতে বদল এলে অ্যাপের Privacy Policy পেজে আপডেট হবে। "
    "প্রশ্ন থাকলে: https://t.me/mahadiai001")

HELP = ("✨🤖✨ Mahadi Ai — তোমার অত্যাধুনিক AI এজেন্ট ✨🤖✨\n━━━━━━━━━━━━━━━━━━━━\n🌐 /menu থেকে ফিচারে চাপ দাও, তারপর শুধু প্রম্পট লেখো — আর কমান্ড লাগবে না।\n━━━━━━━━━━━━━━━━━━━━\n\n"
 "💬 এমনি কথা লেখো, যে ভাষায় লিখবে সেই ভাষাতেই উত্তর দেবো (🧠 Gemini একমাত্র ব্রেইন — সব ভাষা/ফিচার/ছবি)\n"
 "🧠 /gemini প্রশ্ন — Gemini ব্রেইনে সরাসরি উত্তর (সব ভাষা, coding-সহ)\n"
 "🖼 /image বর্ণনা — সুন্দর ছবি (1080×1920)\n🍌 /imagemodels — ছবির মডেল শুধু Nano Banana (মুখ বদলাবে না; নিজের ছবি পাঠিয়ে ক্যাপশনে এডিট লিখলেও হবে)\n🔤 /fonts — বাংলা ফন্ট বেছে নাও (Galada/Tiro/Atma/Hind)\n🖼 /poster লেখা — বাংলা ফন্টে পোস্টার\n"
 "🎵 /music বর্ণনা — গান/মিউজিক বানাও (Gemini Lyria, লিমিটে লোকাল সুর)\n💎 /assets — তোমার পয়েন্ট, রেফারেল, NFT প্যাকেজ এক জায়গায়\n✅ /tasks — Task options: কোন কাজটা করবো বেছে নাও\n🖼️ /nft — Binance NFT mint প্যাকেজ + গাইড (আমি mint করি না, খরচও করি না)\n"
 "🎨 /cartoon — ভয়েস + skill ফাইল দিলে 2D অ্যানিমেশন কার্টুন ভিডিও (ক্যাপশনসহ, মুখ নড়বে)\n🧩 /skills — আমার সব custom skill-এর তালিকা, বেছে নিয়ে কাজ করাও\n"
 "🎞 /vids বিষয় — Google Vids-স্টাইল সিন ভিডিও: বিষয় দিলেই সিন ভাগ করে ভয়েসওভারসহ ভিডিও (দিনে সর্বোচ্চ ২০টা, 🎟️১২ ক্রেডিট; এটা Google Vids নিজে নয়, বটের সিন-ভিডিও)\n"
 "🎬 /flowvideo বর্ণনা — Flow Video (সবাই ৫০ ক্রেডিট ফ্রি, 720p-তে সেকেন্ডে ৩ ক্রেডিট)\n🎟️ /credits — Flow Credits ব্যালেন্স\n🎁 /claim — প্রতিদিন ফ্রি ৫০ ক্রেডিট নাও\n🖼 ছবি পাঠাও — ছবি থেকে Flow Video হবে (১০ ক্রেডিট)\n"
 "🎞 /frames → ছবি পাঠাও → /makevideo — স্লাইডশো\n✂️ /clip — নিজের ভিডিও পাঠিয়ে কাটো/এডিট করো (ক্যাপশনে সময় লেখো: 0:10-0:25, চাইলে 9:16 / mute / speed 1.5)\n✂️ /clip YouTube-লিংক 0:10-0:25 — শুধু নিজের বা অনুমতি থাকা ভিডিওর ক্লিপ (কোনো ওয়াটারমার্ক যোগ হবে না)\n"
 "🔊 /voice — ভয়েস মডেল বেছে নাও (পুরুষ/মহিলা/গভীর/শিশু/রোবট…)\n🔊 /voice male লেখা — পুরুষ ভয়েসে বলো\n🔊 /voice female লেখা — মহিলা ভয়েসে বলো\n🌐 /translate লেখা — অনেক ভাষায় অনুবাদ (English/Hindi/Urdu/Arabic… বাটনে বেছে নাও, auto-detect)\n🌐 /translate hindi লেখা — সরাসরি হিন্দিতে\n✍️ /caption বিষয় — টাইটেল+হ্যাশট্যাগ\n"
 "🎬 /script বিষয় — ভিডিও স্ক্রিপ্ট\n🏷 /title বিষয় — টাইটেল\n#️⃣ /hashtag বিষয় — হ্যাশট্যাগ\n"
 "🔎 /deepsearch বিষয় — গভীর অনুসন্ধান (সারাংশ + সোর্স লিংক)\n👤 /social নাম বা username — Facebook/Instagram/TikTok/YouTube-এ নাম দিয়ে সার্চের লিংক (ছবি থেকে মানুষ চেনা হয় না)\n✨ /prompt বিষয় — সুন্দর Prompt বানাও (বাংলা/English/যেকোনো ভাষা, ছবি/ভিডিও/গল্প/যেকোনো কমান্ডের জন্য)\n🔑 /keyword বিষয় — YouTube Keyword (কপি + .txt ডাউনলোড)\n💻 /code কী বানাবে — Gemini দিয়ে Code (কপি + .txt ডাউনলোড)\n📖 /story বিষয় — ছোট গল্প (কপি + .txt ডাউনলোড)\n📚 /study বিষয় — পড়া বুঝিয়ে দেবো\n❓ /quiz বিষয় — কুইজ\n"
 "🌦 /weather শহর — আবহাওয়া\n🕌 /prayer শহর — নামাজের সময়\n⏰ /remind 5 কাজ — রিমাইন্ডার\n"
 "🧮 /calc 25*4+10 — হিসাব\n🔳 /qr লেখা/লিংক — QR কোড (গ্যালারির ছবি/ভিডিও পাঠালেও QR হবে, ক্যাপশনে লিংক দাও)\n📧 /tempmail — অস্থায়ী ইমেইল বানাও\n📥 /inbox — ইমেইল/OTP দেখো\n🎙 ভয়েস মেসেজ পাঠাও — লেখায় বদলে দেবো\n"
 "▶️ /start — শুরু করো (লগইন লাগবে না; চ্যানেলের কোড প্রোমো সেকশনে বসালেই ৫,০০০ কয়েন ফ্রি, একবারই — মজার টোকেন, টাকা নয়)\n🎙 /clone — তোমার ভয়েস ক্লোন (আনুমানিক)\n👥 /ref — তোমার রেফারেল লিংক ও সংখ্যা\n🪪 /nid — অফিসিয়াল NID গাইড: অফিসিয়াল ওয়েবসাইটের লিংক, ধাপ ও যা লাগবে (বটে কোনো NID/জন্ম নিবন্ধন নম্বর দেবে না)\n🎟️ /promo — প্রোমো কোড বটের ভিতরেই দেওয়া আছে: MAHADI5000, বসালেই ৫,০০০ কয়েন ফ্রি (একবারই, মজার টোকেন — টাকা নয়); চ্যানেলেও (https://t.me/mahadiai001) কোড আছে\n🪙 /points — আমার পয়েন্ট ব্যালেন্স\n❤️ /follow — ফলো / সাবস্ক্রাইব করো\n🔄 /reset — কথা ভুলে যাও\n❓ /help — সাহায্য")

# ---------- Click-feature -> prompt runs it (no command needed again) ----------
ACTION_INFO = {
 "image": ("🖼 ছবি", "ছবির বর্ণনা লেখো — যেমন: সামোসা, গ্রামের সূর্যাস্ত, a cute cat"),
 "vids": ("🎞 Vids সিন ভিডিও", "ভিডিওর বিষয় লেখো — যেমন: বাংলাদেশের নদী / মজার ওয়াজের গল্প। চাইলে নিজের সিন দাও: সিন১ | সিন২ | সিন৩ (সর্বোচ্চ ৮ সিন)।\n📅 দিনে সর্বোচ্চ ২০টা Vids ভিডিও, 🎟️ ১২ ক্রেডিট। ⚠️ এটা Google Vids-এর অ্যাকাউন্ট থেকে আসে না — বট নিজে Google Vids-স্টাইলে সিন সাজিয়ে ভয়েসওভারসহ ভিডিও বানায়; Veo-র মতো চরিত্রের আসল নড়াচড়া নয়।"),
 "grokvideo": ("🚀 Grok ভিডিও", "ভিডিওর বর্ণনা লেখো, অথবা ছবি পাঠাও — Grok Imagine (xAI) দিয়ে আসল মোশন ভিডিও হবে।\n🎟️ Flow ক্রেডিট লাগবে। ⚠️ Grok paid API: Render-এ XAI_API_KEY বসানো না থাকলে চালু হবে না, তখন সৎভাবে জানাবো।"),
 "flowvideo": ("🎬 Flow Video", "ভিডিওর বর্ণনা লেখো, অথবা ছবি পাঠাও — যেমন: বৃষ্টিতে গ্রামের রাস্তা, cinematic\n🎟️ 50 ক্রেডিট ফ্রি/দিন, 720p সেকেন্ডে ৩ ক্রেডিট, 360p সেকেন্ডে ১"),
 "voice": ("🔊 ভয়েস", "যে লেখাটা ভয়েসে শুনতে চাও সেটা লেখো"),
 "translate": ("🌐 অনুবাদ", "যে লেখাটা অনুবাদ করতে চাও সেটা পাঠাও"),
 "caption": ("✍️ ক্যাপশন/টাইটেল", "ভিডিওর বিষয় লেখো — যেমন: মজার ওয়াজ"),
 "script": ("🎬 ভিডিও স্ক্রিপ্ট", "ভিডিওর বিষয় লেখো"),
 "title": ("🏷 টাইটেল", "ভিডিওর বিষয় লেখো"),
 "hashtag": ("#️⃣ হ্যাশট্যাগ", "ভিডিওর বিষয় লেখো"),
 "story": ("📖 গল্প", "গল্পের বিষয় লেখো — যেমন: একটা ছোট্ট পাখি"),
 "study": ("📚 পড়াশোনা", "যে বিষয়টা বুঝতে চাও সেটা লেখো"),
 "quiz": ("❓ কুইজ", "কুইজের বিষয় লেখো — যেমন: বাংলাদেশ"),
 "weather": ("🌦 আবহাওয়া", "শহরের নাম লেখো — যেমন: Dhaka"),
 "prayer": ("🕌 নামাজের সময়", "শহরের নাম লেখো — যেমন: Dhaka"),
 "remind": ("⏰ রিমাইন্ডার", "এভাবে লেখো: 5 ওষুধ খাও  (5 = মিনিট)"),
 "calc": ("🧮 ক্যালকুলেটর", "হিসাবটা লেখো — যেমন: 25*4+10"),
 "qr": ("🔳 QR কোড", "লিংক/লেখা পাঠাও, অথবা গ্যালারি থেকে ছবি/ভিডিও পাঠাও (ক্যাপশনে লিংক দিলে QR-এ সেই লিংক যাবে, ছবিটা QR-এর মাঝখানে বসবে)"),
 "poster": ("🖼 পোস্টার", "পোস্টারের বাংলা লেখাটা পাঠাও"),
 "clone_text": ("🎙 ক্লোন ভয়েস", "যে লেখাটা ক্লোন ভয়েসে শুনতে চাও সেটা লেখো"),
 "keyword": ("🔑 Keyword", "ভিডিওর বিষয় লেখো — যেমন: মজার ওয়াজ"),
 "code": ("💻 Code", "কীসের code চাও লেখো — যেমন: python calculator / html login page"),
 "prompt": ("✨ Prompt Maker", "কীসের prompt চাও লেখো — যেমন: ছবির জন্য গ্রামের সূর্যাস্ত / english: a cat video / hindi: গল্পের prompt"),
 "deepsearch": ("🔎 Deep Search", "যে বিষয়ে গভীরভাবে জানতে চাও লেখো — যেমন: বাংলাদেশের ইতিহাস / AI কীভাবে কাজ করে"),
 "clip": ("✂️ ভিডিও এডিট/ক্লিপ", "নিজের ভিডিও পাঠাও ক্যাপশনে সময়সহ — যেমন: 0:10-0:25 (চাইলে লেখো 9:16, mute, speed 1.5)। অথবা নিজের/অনুমতি থাকা YouTube লিংক + সময় পাঠাও — যেমন: https://youtu.be/xxxx 0:10-0:25। কোনো ওয়াটারমার্ক যোগ হবে না। ⚠️ অন্যের কপিরাইট ভিডিও ক্লিপ করা যাবে না।"),
 "socialsearch": ("👤 নাম/Username সার্চ", "নাম বা username লেখো — যেমন: Mahadi Khan / @username। ⚠️ ছবি থেকে মানুষ চেনা বা কারো অ্যাকাউন্ট বের করা হয় না; শুধু নাম দিয়ে সার্চ করার লিংক দেবো।"),
 "promo": ("🎟️ প্রোমো কোড", PROMO_CHANNEL_TEXT+"\n\n👇 কোডটা কপি করে নিচে পেস্ট করে পাঠাও:"),
 "music": ("🎵 গান বানাও", "গানের বর্ণনা লেখো — যেমন: শান্ত লোফি পিয়ানো / বৃষ্টির দিনের সুর / happy folk tune"),
 "broadcast": ("📢 Broadcast", "সবার কাছে পাঠানোর মেসেজটা লেখো"),
 "cartoon": ("🎨 2D কার্টুন ভিডিও", "১) 🎙 তোমার ভয়েস/অডিও পাঠাও  ২) 🧩 skill ফাইল পাঠাও (.md/.txt/.zip) — দুটো পেলেই আমি নিজে 2D অ্যানিমেশন কার্টুন ভিডিও বানিয়ে দেবো (চরিত্র নড়বে, মুখ ভয়েসের সাথে নড়বে, বাংলা ক্যাপশন থাকবে)।\nশুধু ভয়েস দিলেও হবে — তখন বাটনে চাপ দিলেই ডিফল্ট স্টাইলে বানাবো। স্ক্রিপ্ট/টাইটেল লিখে পাঠালেও নেবো।"),
}
ACTION_FEATURE = {"image":"image","flowvideo":"video","grokvideo":"video","vids":"vids","clip":"video","cartoon":"cartoon","voice":"voice","poster":"poster","music":"music",
                  "clone_text":"clone","weather":"tools","prayer":"tools","remind":"tools",
                  "calc":"tools","qr":"tools"}
ACTION_EXTRA = {"study":[("❓ কুইজ","act:quiz")],
                "script":[("🏷 টাইটেল","act:title"),("#️⃣ হ্যাশট্যাগ","act:hashtag")],
                "caption":[("🎬 স্ক্রিপ্ট •🎟️৬","act:script"),("🏷 টাইটেল","act:title")],
                "hashtag":[("🔑 Keyword","act:keyword"),("🏷 টাইটেল","act:title")],
                "keyword":[("#️⃣ হ্যাশট্যাগ","act:hashtag"),("🏷 টাইটেল","act:title")],
                "story":[("✨ Prompt Maker","act:prompt")],
                "prompt":[("📖 গল্প","act:story")],
                "image":[("🍌 ছবির মডেল","imagemodels"),("🔤 ফন্ট","fonts")],
                "flowvideo":[("🚀 Grok ভিডিও","grokvideo"),("🎟️ আমার Credits","flowcredits"),("🎁 আজকের ফ্রি ক্রেডিট","flowclaim")],
                "grokvideo":[("🎬 Flow Video","flowvideo"),("🎟️ Credits","flowcredits")],
                "vids":[("🎬 Flow Video","act:flowvideo"),("🎟️ Credits","flowcredits")],
                "clip":[("🎬 Flow Video","act:flowvideo")],
                "voice":[("🔊 ভয়েস মডেল","voice")],
                "poster":[("🔤 ফন্ট বেছে নাও","fonts")],
                "music":[("💎 Assets","assets"),("✅ Task options","tasks")],
                "cartoon":[("🧩 আমার Skills","skills"),("🎬 Flow Video","act:flowvideo")]}

def action_keyboard(action=None):
    if action == "promo":
        return PROMO_CHANNEL_KEYBOARD
    rows = []
    extra = ACTION_EXTRA.get(action or "", [])
    if extra: rows.append([{"text": t, "callback_data": d} for t, d in extra])
    rows.append([{"text": "💬 AI চ্যাট", "callback_data": "chat"},
                 {"text": "🌐 সব ফিচার", "callback_data": "menu"},
                 {"text": "❌ বাতিল", "callback_data": "act:cancel"}])
    return {"inline_keyboard": rows}

def clear_pending(chat):
    pending_action.pop(chat, None); pending_image.discard(chat)
    pending_clip_file.pop(chat, None); pending_clip_link.pop(chat, None)
    cartoon_jobs.pop(chat, None); pending_skill.pop(chat, None)
    pending_translate_target.pop(chat, None)

def get_pending(chat):
    item = pending_action.get(chat)
    if not item: return None
    action, ts = item
    if time.time() - ts > PENDING_TTL:
        pending_action.pop(chat, None); return None
    return action

def set_pending(chat, action, announce=True):
    feat = ACTION_FEATURE.get(action)
    if feat and not feature_on(feat):
        send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।", reply_markup=action_keyboard()); return False
    clear_pending(chat)
    pending_action[chat] = (action, time.time())
    if action == "image": pending_image.add(chat)
    if announce:
        label, hint = ACTION_INFO[action]
        if action == "promo":
            # Posted code shown tap-to-copy (Mahadi 29 Dec 2026).
            send_text(chat, PROMO_CHANNEL_TEXT+"\n\n🎟️ প্রোমো কোড বসানোর জায়গা 👇\nকোডটা কপি করে এখন এখানে পেস্ট করে পাঠাও:",
                      reply_markup=action_keyboard(action), parse_mode="HTML")
        else:
            send_text(chat, f"✨ {label} চালু ✅ ✨\n━━━━━━━━━━━━━━━━━━━━\n🎟️ {credit_cost_label(action)} • 🪙 ব্যালেন্স {_bn_num(feature_balance(chat))}\n👇 এখন শুধু প্রম্পট লেখো, সাথে সাথে কাজ শুরু করবো — আর কমান্ড লাগবে না।\n{hint}" + (f"\n{image_limit_line(chat)}" if action == "image" else ""),
                      reply_markup=action_keyboard(action))
    return True

def _again(chat, action):
    # Sticky mode: next prompt runs same feature again, no command/click needed.
    pending_action[chat] = (action, time.time())
    label = ACTION_INFO[action][0]
    send_text(chat, f"✅ হয়ে গেছে। আবার {label} চাইলে শুধু নতুন প্রম্পট লেখো — কমান্ড লাগবে না। ({credit_cost_label(action)} • ব্যালেন্স {_bn_num(feature_balance(chat))})",
              reply_markup=action_keyboard(action))

last_result = {}  # chat -> (kind, title, text) for 📋 copy / 📥 .txt download
RESULT_NAMES = {"keyword":"keyword","code":"code","story":"story","hashtag":"hashtag",
                "prompt":"prompt","caption":"caption","script":"script","title":"title",
                "study":"study","quiz":"quiz","deepsearch":"deep-search"}
def _copy_chunks(text):
    # Telegram copy_text button holds max 256 chars: split long text
    # into labelled copy buttons at grapheme/word boundaries (never
    # inside a Bengali conjunct or emoji). Up to 10 chunks; the .txt
    # download always carries the complete text.
    text = text.strip()
    if len(text) <= 256:
        return [[{"text": "📋 কপি করো", "copy_text": {"text": text}}]]
    chunks, rest = [], text
    while rest and len(chunks) < 10:
        if len(rest) <= 256:
            chunks.append(rest); rest = ""; break
        cut = rest.rfind("\n", 0, 256)
        if cut < 120: cut = rest.rfind(" ", 0, 256)
        if cut < 120: cut = len(safe_truncate(rest, 256))
        chunks.append(rest[:cut].strip()); rest = rest[cut:].strip()
    rows = []
    for i in range(0, len(chunks), 2):
        rows.append([{"text": f"📋 কপি {_bn_digits(j+1)}", "copy_text": {"text": chunks[j]}}
                     for j in range(i, min(i+2, len(chunks)))])
    return rows
def result_keyboard(chat, action, text):
    rows = _copy_chunks(text)
    rows.append([{"text": "📥 .txt ডাউনলোড", "callback_data": "dl:last"},
                 {"text": "💬 AI চ্যাট", "callback_data": "chat"},
                 {"text": "🌐 সব ফিচার", "callback_data": "menu"}])
    return {"inline_keyboard": rows}
def send_result(chat, action, arg, text):
    text = fix_text(text).strip()
    last_result[chat] = (action, arg, text)
    hint = "\n\n📋 নিচের কপি বাটনে চাপ দিলেই কপি হবে। লম্বা লেখা হলে কপি ১, কপি ২... পরপর চাপো, অথবা 📥 .txt ডাউনলোড করে পুরোটা একসাথে নাও।"
    return send_text(chat, text + hint, reply_markup=result_keyboard(chat, action, text))
def send_last_download(chat):
    item = last_result.get(chat)
    if not item:
        send_text(chat, "আগে গল্প/হ্যাশট্যাগ/প্রম্পট/keyword/code বানাও, তারপর ডাউনলোড বাটন চাপো।"); return
    action, arg, text = item
    name = "mahadi-ai-" + RESULT_NAMES.get(action, "result") + ".txt"
    api("sendDocument", {"chat_id": chat,
        "caption": f"📥 {name} — পুরো লেখাটা এই ফাইলে আছে, ডাউনলোড করে নাও।"},
        files={"document": (name, text.encode("utf-8"), "text/plain; charset=utf-8")})

def deep_search(chat, arg):
    typing(chat)
    q=urllib.parse.quote(arg)
    target=detect_user_language(arg or "", default="bn")
    prompt=(f"বিষয়/Topic: {arg}\nএই বিষয়ে গভীর অনুসন্ধানের মতো করে বিস্তারিত, গোছানো উত্তর দাও: "
            "১) সারাংশ ২) মূল তথ্য/ইতিহাস ধাপে ধাপে ৩) গুরুত্বপূর্ণ পয়েন্ট বুলেটে ৪) সাধারণ ভুল ধারণা থাকলে ঠিক করে দাও ৫) শেষে 'আরও জানতে' কী খুঁজবে। "
            "নিশ্চিত না হলে বানিয়ে বলো না।\n" + _lang_instruction(target, "deepsearch"))
    text=None; grounded=False
    if _gemini_ready("deep"):
        try:
            out=_gemini().deep(prompt+"\nশেষে সোর্সের নাম/লিংক থাকলে দাও।")
            if out and _usable(out):
                out=clean_reply(out)
                # Deep Search summary: Gemini proofread in every language
                out=proofread_text(out, request=prompt, kind="deepsearch", target=target) or out
                out=_enforce_language(out, target,
                        [{"role":"system","content":SYSTEM+" "+_lang_instruction(target)}], prompt, "deepsearch")
                if out:
                    text=out; grounded=True
        except Exception as e:
            _gemini_failed("deep", e)
    if not text:
        text=ai_task(prompt, kind="deepsearch", arg=arg)
    kb={"inline_keyboard":[
      [{"text":"🔎 Google সার্চ","url":f"https://www.google.com/search?q={q}"},{"text":"🦆 DuckDuckGo","url":f"https://duckduckgo.com/?q={q}"}],
      [{"text":"📚 Wikipedia","url":f"https://bn.wikipedia.org/w/index.php?search={q}"},{"text":"▶️ YouTube","url":f"https://www.youtube.com/results?search_query={q}"}],
      [{"text":"📥 .txt ডাউনলোড","callback_data":"dl:last"},{"text":"💬 AI চ্যাট","callback_data":"chat"},{"text":"🌐 সব ফিচার","callback_data":"menu"}]]}
    last_result[chat]=("deepsearch",arg,fix_text(text).strip())
    _notes={"bn": ("\n\n🌐 Gemini Google Search grounding দিয়ে তৈরি। তবু গুরুত্বপূর্ণ তথ্য নিচের সোর্সে যাচাই করো।"
              if grounded else
              "\n\n🔎 নিচের লিংকে আসল ওয়েব সোর্স দেখো — AI সারাংশে ভুল থাকতে পারে, গুরুত্বপূর্ণ তথ্য সোর্সে যাচাই করো।"),
            "en": "\n\n🌐 Made with Gemini. Please verify important facts in the sources below.",
            "hi": "\n\n🌐 Gemini से बनाया गया है। महत्वपूर्ण तथ्य नीचे के स्रोतों में जाँच लो।",
            "ur": "\n\n🌐 Gemini سے بنایا گیا ہے۔ اہم معلومات نیچے کے ذرائع میں جانچ لو۔",
            "ar": "\n\n🌐 صُنع بواسطة Gemini. تحقق من المعلومات المهمة في المصادر أدناه."}
    src_note=_notes.get(target, "")
    send_text(chat, fix_text(text).strip()+src_note, reply_markup=kb)

def social_search(chat, arg):
    name=arg.strip().lstrip("@")
    q=urllib.parse.quote(name); u=urllib.parse.quote(name.replace(" ",""))
    text=(f"👤 নাম/Username সার্চ: {arg}\n\n"
          "নিচের বাটনে চাপ দিলে ওই নাম/username দিয়ে Facebook, Instagram, TikTok, YouTube, X আর Google-এ সার্চ খুলবে।\n\n"
          "⚠️ সত্যি কথা: ছবি/মুখ দেখে মানুষ চেনা (facial recognition) আমি করি না, আর একই নামের প্রোফাইল মানেই সেই মানুষের অ্যাকাউন্ট নয়। "
          "সার্চে যা আসবে, নিজে যাচাই করে নাও — ছবি, পোস্ট, ফলোয়ার দেখে নিশ্চিত হও।")
    kb={"inline_keyboard":[
      [{"text":"👍 Facebook সার্চ","url":f"https://www.facebook.com/search/people/?q={q}"},{"text":"📸 Instagram","url":f"https://www.instagram.com/{u}/"}],
      [{"text":"🎵 TikTok","url":f"https://www.tiktok.com/@{u}"},{"text":"▶️ YouTube","url":f"https://www.youtube.com/results?search_query={q}"}],
      [{"text":"𝕏 X (Twitter)","url":f"https://x.com/search?q={q}&f=user"},{"text":"🔎 Google","url":f"https://www.google.com/search?q={q}+facebook+instagram+tiktok"}],
      [{"text":"💬 AI চ্যাট","callback_data":"chat"},{"text":"🌐 সব ফিচার","callback_data":"menu"}]]}
    send_text(chat, text, reply_markup=kb)


# ---------- video editing / clipping (own video + own/allowed YouTube) ----------
CLIP_NOTE = ("✂️ কোনো ওয়াটারমার্ক যোগ করা হয়নি। "
             "⚠️ শুধু নিজের ভিডিও বা যার অনুমতি আছে (বা Creative Commons) সেটাই ক্লিপ/আপলোড করো — "
             "অন্যের কপিরাইট ভিডিও ক্লিপ করে ছাড়লে কপিরাইট ক্লেইম/স্ট্রাইক আসতে পারে। "
             "ভিডিওতে আগে থেকে থাকা ওয়াটারমার্ক আমি মুছি না।")

def _bn_to_en_digits(t):
    return str(t or "").translate(str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789"))

def _parse_time_token(tok):
    tok = tok.strip()
    if ":" in tok:
        parts = [float(x) for x in tok.split(":")]
        sec = 0.0
        for x in parts: sec = sec * 60 + x
        return sec
    return float(tok)

def parse_clip_spec(text):
    """-> (start, end_or_None, opts) from '0:10-0:25 9:16 mute speed 1.5' etc."""
    t = _bn_to_en_digits(text or "")
    low = t.lower()
    opts = {"vertical": bool(re.search(r"9\s*[:x]\s*16|vertical|shorts|খাড়া|লম্বা", low)),
            "mute": bool(re.search(r"\bmute\b|শব্দ বন্ধ|সাউন্ড বন্ধ|no audio", low)),
            "speed": 1.0}
    m = re.search(r"speed\s*[:=]?\s*([0-9]*\.?[0-9]+)", low)
    if m:
        try: opts["speed"] = min(2.0, max(0.5, float(m.group(1))))
        except Exception: pass
    # range: 0:10-0:25 / 10-25 / 10 to 25 / ১০ থেকে ২৫
    m = re.search(r"(\d+(?::\d{1,2}){0,2}(?:\.\d+)?)\s*(?:-|–|—|to|থেকে)\s*(\d+(?::\d{1,2}){0,2}(?:\.\d+)?)", t)
    if m:
        try:
            a, b = _parse_time_token(m.group(1)), _parse_time_token(m.group(2))
            if b > a: return a, b, opts
        except Exception: pass
    # start + duration: '10 +15' / 'start 10 duration 15'
    m = re.search(r"(?:start|শুরু)?\s*(\d+(?::\d{1,2}){0,2})\s*(?:\+|duration|দৈর্ঘ্য)\s*(\d+(?:\.\d+)?)", t)
    if m:
        try:
            a = _parse_time_token(m.group(1)); return a, a + float(m.group(2)), opts
        except Exception: pass
    # single time = start, default 30s clip
    m = re.search(r"(?<![\w/.-])(\d+(?::\d{1,2}){1,2})(?![\w.-])", t)
    if m:
        try:
            a = _parse_time_token(m.group(1)); return a, a + 30, opts
        except Exception: pass
    return 0.0, None, opts  # whole video (capped in clip_video)

def _probe_duration(path):
    try:
        out = subprocess.check_output(
            ["ffprobe", "-v", "error", "-show_entries", "format=duration",
             "-of", "csv=p=0", path], text=True, timeout=60)
        return float(out.strip())
    except Exception:
        pass
    try:  # no ffprobe on Render: parse ffmpeg -i banner
        r = subprocess.run([ffmpeg_bin(), "-i", path], capture_output=True,
                           text=True, timeout=60)
        m = re.search(r"Duration: (\d+):(\d+):([\d.]+)", r.stderr or "")
        if m: return int(m.group(1))*3600 + int(m.group(2))*60 + float(m.group(3))
    except Exception:
        pass
    return None

def clip_video_bytes(data, start=0.0, end=None, vertical=False, mute=False, speed=1.0):
    """Trim/edit own video with ffmpeg. No credit/watermark added.
    Returns (mp4_bytes, duration_seconds)."""
    with tempfile.TemporaryDirectory() as d:
        src, out = os.path.join(d, "in.mp4"), os.path.join(d, "out.mp4")
        open(src, "wb").write(data)
        dur = _probe_duration(src)
        start = max(0.0, float(start or 0))
        if dur and start >= dur: start = max(0.0, dur - 1)
        if end is None: end = dur if dur else start + 60
        end = float(end)
        if dur: end = min(end, dur)
        if end - start > 180: end = start + 180  # 3-min cap, keeps file sendable
        if end <= start: end = start + min(30, (dur - start) if dur else 30)
        vf = []
        if vertical:
            vf.append("scale=1080:1920:force_original_aspect_ratio=increase:flags=lanczos,crop=1080:1920")
        else:
            vf.append("scale='min(1920,iw)':-2")
        if speed and abs(speed - 1.0) > 0.01:
            vf.append(f"setpts=PTS/{speed}")
        vf.append("format=yuv420p")
        args = ["-ss", f"{start:.3f}", "-i", src, "-t", f"{(end-start):.3f}",
                "-vf", ",".join(vf),
                "-c:v", "libx264", "-preset", "medium", "-crf", "18",
                "-movflags", "+faststart"]
        if mute:
            args += ["-an"]
        else:
            af = f"atempo={speed}" if speed and abs(speed - 1.0) > 0.01 else "anull"
            args += ["-af", af, "-c:a", "aac", "-b:a", "160k"]
        args.append(out)
        ffmpeg(args)
        return open(out, "rb").read(), (end - start) / (speed or 1.0)

def send_clip_result(chat, vid, seconds, label="ক্লিপ"):
    cap = f"✂️ তোমার {label} তৈরি! ({seconds:.0f} সেকেন্ড)\n" + CLIP_NOTE
    api("sendVideo", {"chat_id": chat, "supports_streaming": "true",
                      "caption": safe_truncate(cap, 900)},
        files={"video": ("mahadi-ai-clip.mp4", vid, "video/mp4")})
    api("sendDocument", {"chat_id": chat, "caption": "📥 ফুল কোয়ালিটি ক্লিপ ফাইল (ওয়াটারমার্ক ছাড়া)"},
        files={"document": ("mahadi-ai-clip.mp4", vid, "video/mp4")})

def clip_own_video(chat, file_id, spec_text):
    if not charge_feature(chat, "clip"):
        return
    start, end, opts = parse_clip_spec(spec_text)
    typing(chat, "upload_video")
    send_text(chat, "✂️ তোমার ভিডিওটা কাটছি/এডিট করছি...")
    try:
        data = download_file(file_id)
    except Exception:
        feature_refund(chat, "clip")
        send_text(chat, "ভিডিওটা নামাতে পারলাম না। 🎟️ ৮ ক্রেডিট ফেরত। Telegram বটে ২০MB-এর বড় ফাইল নামানো যায় না — ছোট/কমপ্রেস করে আবার পাঠাও।")
        return
    try:
        vid, secs = clip_video_bytes(data, start, end, **opts)
    except Exception as e:
        log.warning("clip own %s", e)
        feature_refund(chat, "clip")
        send_text(chat, "এই ভিডিওটা কাটতে সমস্যা হলো। 🎟️ ৮ ক্রেডিট ফেরত। MP4 ভিডিও পাঠাও, সময় এভাবে লেখো: 0:10-0:25")
        return
    send_clip_result(chat, vid, secs)
    _again(chat, "clip")

def is_youtube_link(url):
    return bool(re.search(r"(youtube\.com/(watch|shorts|live)|youtu\.be/)", url or "", re.I))

def ask_clip_link_confirm(chat, url, spec_text):
    start, end, opts = parse_clip_spec(spec_text)
    if end is None: end = start + 30
    if end - start > 180: end = start + 180
    pending_clip_link[chat] = (url, start, end, opts, time.time())
    send_text(chat,
        f"✂️ YouTube ক্লিপ: {start:.0f}s → {end:.0f}s ({end-start:.0f} সেকেন্ড)\n{url}\n\n"
        "⚠️ এটা কি তোমার নিজের ভিডিও, নাকি মালিকের অনুমতি / Creative Commons আছে?\n"
        "অন্যের কপিরাইট ভিডিও হলে ক্লিপ করা যাবে না। কোনো ওয়াটারমার্ক যোগ হবে না, "
        "কিন্তু আগে থেকে থাকা ওয়াটারমার্ক মুছবো না।",
        reply_markup={"inline_keyboard": [
            [{"text": "✅ হ্যাঁ, আমার / অনুমতি আছে", "callback_data": "clipok"}],
            [{"text": "❌ না, বাতিল", "callback_data": "clipno"}]]})

def clip_youtube(chat, url, start, end, opts):
    if not charge_feature(chat, "clip"):
        return
    typing(chat, "upload_video")
    send_text(chat, "✂️ ক্লিপটা বানাচ্ছি, একটু অপেক্ষা করো...")
    ytdlp = os.path.expanduser("~/workspace/.venv-ytdlp/bin/yt-dlp")
    if not os.path.exists(ytdlp):
        import shutil
        ytdlp = shutil.which("yt-dlp") or (sys.executable + " -m yt_dlp")
    with tempfile.TemporaryDirectory() as d:
        tmpl = os.path.join(d, "src.%(ext)s")
        cmd = ytdlp.split() + ["--no-playlist", "--max-filesize", "45M",
               "-f", "best[height<=720][ext=mp4]/best[height<=720]/best",
               "--download-sections", f"*{start:.1f}-{end:.1f}",
               "--force-keyframes-at-cuts", "-o", tmpl, url]
        try:
            subprocess.run(cmd, check=True, capture_output=True, timeout=420)
        except Exception as e:
            log.warning("yt clip %s", e)
            feature_refund(chat, "clip")
            send_text(chat, "এই লিংক থেকে ক্লিপ বানানো গেল না। 🎟️ ৮ ক্রেডিট ফেরত। ভিডিওটা প্রাইভেট/বয়স-সীমাবদ্ধ/লগইন-লাগা হতে পারে, "
                            "অথবা YouTube বাধা দিচ্ছে। নিজের ভিডিও ফাইলটা সরাসরি পাঠালে কেটে দেবো।")
            return
        files = [os.path.join(d, f) for f in os.listdir(d) if f.startswith("src.")]
        if not files:
            feature_refund(chat, "clip")
            send_text(chat, "ক্লিপটা পাওয়া গেল না। 🎟️ ৮ ক্রেডিট ফেরত। নিজের ভিডিও ফাইলটা সরাসরি পাঠাও, কেটে দেবো।")
            return
        data = open(files[0], "rb").read()
    try:
        # section already trimmed; re-encode for edit options (9:16/mute/speed), no watermark
        vid, secs = clip_video_bytes(data, 0, None, **opts)
    except Exception as e:
        log.warning("yt clip encode %s", e); vid, secs = data, end - start
    send_clip_result(chat, vid, secs, label="YouTube ক্লিপ")
    _again(chat, "clip")


# ---------- Music: Gemini Lyria try, local synth fallback ----------
def local_music(prompt, seconds=20):
    """Pleasant local instrumental (pad chords + pentatonic plucks),
    seeded by the prompt, mood from keywords. Returns (bytes, mime, ext):
    MP3, or WAV if ffmpeg is unavailable. Never fails the user."""
    import struct as _struct
    low = (prompt or "").lower()
    if any(w in low for w in ("sad", "দুঃখ", "কষ্ট", "বিরহ")):
        root, scale, chords = 220.0, [0, 3, 5, 7, 10], [(0, 3, 7), (-4, 0, 3), (-2, 2, 5), (0, 3, 7)]
    elif any(w in low for w in ("happy", "আনন্দ", "মজা", "folk", "লোক", "উৎসব")):
        root, scale, chords = 261.63, [0, 2, 4, 7, 9], [(0, 4, 7), (5, 9, 12), (7, 11, 14), (0, 4, 7)]
    else:  # calm / lofi / rain / default
        root, scale, chords = 246.94, [0, 2, 4, 7, 9], [(0, 4, 7), (-3, 0, 4), (5, 9, 12), (7, 11, 14)]
    rng = random.Random(int(hashlib.md5((prompt or "mahadi").encode()).hexdigest()[:8], 16))
    sr, total = 44100, int(seconds * 44100)
    samples = [0.0] * total
    chord_len = total // len(chords)
    for ci, chord in enumerate(chords):
        start = ci * chord_len
        for semi in chord:
            f = root * (2 ** (semi / 12))
            for i in range(chord_len):
                t = i / sr
                env = min(1.0, i / (sr * 0.8)) * min(1.0, (chord_len - i) / (sr * 0.8))
                samples[start + i] += env * 0.10 * (math.sin(2 * math.pi * f * t)
                                                    + 0.4 * math.sin(4 * math.pi * f * t))
        for st in range(8):  # pluck melody over the chord
            semi = rng.choice(scale) + rng.choice((12, 12, 19))
            f = root * (2 ** (semi / 12))
            at = start + int(st * chord_len / 8)
            for i in range(min(int(sr * 0.9), total - at)):
                t = i / sr
                samples[at + i] += 0.16 * math.exp(-3.2 * t) * (
                    math.sin(2 * math.pi * f * t) + 0.3 * math.sin(6 * math.pi * f * t))
    peak = max(0.01, max(abs(x) for x in samples)); gain = 0.85 / peak
    with tempfile.TemporaryDirectory() as d:
        wav_path, mp3_path = os.path.join(d, "music.wav"), os.path.join(d, "music.mp3")
        with wave.open(wav_path, "wb") as w:
            w.setnchannels(1); w.setsampwidth(2); w.setframerate(sr)
            w.writeframes(b"".join(_struct.pack("<h", int(max(-1, min(1, x * gain)) * 32767))
                                   for x in samples))
        try:
            ffmpeg(["-i", wav_path, "-codec:a", "libmp3lame", "-b:a", "160k", mp3_path])
            return open(mp3_path, "rb").read(), "audio/mpeg", "mp3"
        except Exception:
            return open(wav_path, "rb").read(), "audio/wav", "wav"

def send_music(chat, prompt):
    if not feature_on("music"):
        return send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।")
    typing(chat, "upload_voice")
    send_text(chat, "🎵 গান বানাচ্ছি... Gemini Lyria দিয়ে চেষ্টা করছি, "
                    "লিমিট শেষ হলে লোকাল সুর দেবো।")
    data = mime = ext = None; source = None
    if _gemini_ready("music"):
        try:
            data, mime = _gemini().music(
                prompt + "\nInstrumental clip, about 30 seconds, no copyrighted melody.")
            if data and len(data) > 5000:
                ext = "mp3" if ("mpeg" in (mime or "") or "mp3" in (mime or "")) else "wav"
                mime = mime or "audio/mpeg"; source = "lyria"
            else:
                data = None; _gemini_cooldown["music"] = time.time() + 300
        except Exception as e:
            _gemini_failed("music", e)
    if not data:
        data, mime, ext = local_music(prompt); source = "local"
    note = ("🎵 Gemini Lyria দিয়ে তৈরি।" if source == "lyria" else
            "🎵 Lyria-র ফ্রি লিমিট শেষ, তাই এবার লোকাল সুর বানিয়ে দিলাম।")
    cap = safe_truncate(f"🎵 {prompt}\n{note}", 900)
    api("sendAudio", {"chat_id": chat, "caption": cap,
                      "title": safe_truncate(prompt, 60), "performer": "Mahadi Ai"},
        files={"audio": (f"mahadi-ai-music.{ext}", data, mime)})
    api("sendDocument", {"chat_id": chat, "caption": "📥 গানের ফাইল ডাউনলোড করে নাও"},
        files={"document": (f"mahadi-ai-music.{ext}", data, mime)})
    return source

def extract_music_intent(text):
    """'গান বানাও: বৃষ্টির সুর' / 'একটা লোফি গান বানাও' / 'make music: lofi'."""
    t = text.strip()
    if re.search(r"কীভাবে|কিভাবে|how to|কেন", t.lower()): return None
    m = re.match(r"^(?:গান|মিউজিক|সুর|music|song|tune)\s*"
                 r"(?:বানাও|বানিয়ে দাও|তৈরি করো|দাও|banao|dao|:|-)\s*[:\-]?\s*(.+)$", t, re.I | re.S)
    if m and len(m.group(1).strip()) >= 2: return m.group(1).strip()
    m = re.match(r"^(?:একটা|একটি|a|an)?\s*(.+?)\s*(?:গান|মিউজিক|সুর)\s*"
                 r"(?:বানাও|বানিয়ে দাও|তৈরি করো|দাও|চাই)\s*[!.।]*$", t, re.I | re.S)
    if m and len(m.group(1).strip()) >= 2: return m.group(1).strip() + " গান"
    m = re.match(r"^(?:make|create|generate)\s+(?:me\s+)?(?:a\s+)?(?:music|song|tune)"
                 r"(?:\s+of|\s*:)?\s*(.+)$", t, re.I | re.S)
    if m and len(m.group(1).strip()) >= 2: return m.group(1).strip()
    if re.fullmatch(r"(?:গান|মিউজিক|music|song)\s*(?:বানাও|চাই|banao)?\s*[!.।]*", t, re.I):
        return ""
    return None

# ---------- Assets / Task options / Binance NFT package ----------
def send_assets(chat):
    if not feature_on("assets"):
        return send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।")
    text = ("💎 Assets — তোমার সবকিছু এক জায়গায়\n\n"
            f"🪙 পয়েন্ট ব্যালেন্স: {points_balance(chat)} পয়েন্ট "
            "(মজার পয়েন্ট — টাকা/ক্রিপ্টো নয়, তোলা যাবে না)\n"
            f"🧩 ফিচার ক্রেডিট: {feature_balance(chat)}  •  🎬 Flow ক্রেডিট: {flow_balance(chat)}\n"
            f"👥 রেফারেল: {ref_count(chat)} জন\n"
            "🎟️ প্রোমো কোড বটের ভিতরেও দেওয়া আছে: MAHADI5000 — /promo-তে বসালেই ৫,০০০ কয়েন ফ্রি (একবারই)। চ্যানেলেও কোড আছে: "+TELEGRAM_URL+"\n"
            "🖼 ছবি: /image বর্ণনা (শুধু Nano Banana, মুখ বদলাবে না)\n"
            "🎵 গান: /music বর্ণনা (Gemini Lyria → লোকাল সুর)\n"
            "🖼️ Binance NFT: /nft — mint প্যাকেজ + গাইড ডাউনলোড\n\n"
            "⚠️ সত্যি কথা: পয়েন্ট দিয়ে NFT mint হয় না, আর আমি তোমার হয়ে "
            "mint/খরচ করি না। NFT বানাতে নিজের Binance অ্যাকাউন্টে নিজেকেই "
            "করতে হবে — গাইডটা /nft-তে আছে।")
    kb = {"inline_keyboard": [
        [{"text": "🪙 আমার পয়েন্ট", "callback_data": "points"},
         {"text": "🎟️ প্রোমো কোড", "callback_data": "promo"}],
        [{"text": "👥 রেফারেল লিংক", "callback_data": "ref"},
         {"text": "🖼️ Binance NFT প্যাকেজ", "callback_data": "nft"}],
        [{"text": "🎵 গান বানাও", "callback_data": "music"},
         {"text": "🖼 ছবি বানাও", "callback_data": "image"}],
        [{"text": "✅ Task options", "callback_data": "tasks"},
         {"text": "🌐 সব ফিচার", "callback_data": "menu"}]]}
    return send_text(chat, text, reply_markup=kb)

def send_tasks(chat):
    """Task options menu: pick the job, then just write the prompt."""
    text = ("✅ Task options — কোন কাজটা করবো বেছে নাও 👇\n"
            "বাটনে চাপ দিলে তারপর শুধু বিষয়/প্রম্পট লিখলেই হবে, কমান্ড লাগবে না।")
    kb = {"inline_keyboard": [
        [{"text": "🎬 স্ক্রিপ্ট •🎟️৬", "callback_data": "act:script"},
         {"text": "🏷 টাইটেল •🎟️২", "callback_data": "act:title"},
         {"text": "#️⃣ হ্যাশট্যাগ •🎟️১", "callback_data": "act:hashtag"}],
        [{"text": "✍️ ক্যাপশন •🎟️৩", "callback_data": "act:caption"},
         {"text": "🔑 Keyword •🎟️৩", "callback_data": "act:keyword"},
         {"text": "✨ Prompt •🎟️৪", "callback_data": "act:prompt"}],
        [{"text": "📖 গল্প •🎟️৬", "callback_data": "act:story"},
         {"text": "📚 পড়াশোনা •🎟️৪", "callback_data": "act:study"},
         {"text": "❓ কুইজ •🎟️৩", "callback_data": "act:quiz"}],
        [{"text": "💻 Code •🎟️৮", "callback_data": "act:code"},
         {"text": "🔎 Deep Search •🎟️৮", "callback_data": "act:deepsearch"},
         {"text": "🌐 অনুবাদ •🎟️২", "callback_data": "translate"}],
        [{"text": "🖼 ছবি •🎟️১০", "callback_data": "image"},
         {"text": "🎵 গান •🎟️১৫", "callback_data": "music"},
         {"text": "🎬 Flow Video •🎟️১০-৯০", "callback_data": "flowvideo"}],
        [{"text": "💎 Assets • ফ্রি", "callback_data": "assets"},
         {"text": "🌐 সব ফিচার", "callback_data": "menu"}]]}
    return send_text(chat, text, reply_markup=kb)

NFT_DIR = os.path.join(BASE, "nft-package")
NFT_ZIP = os.path.join(BASE, "mahadi-ai-binance-nft-package.zip")
def nft_package_bytes():
    if os.path.exists(NFT_ZIP):
        return open(NFT_ZIP, "rb").read()
    import io as _io, zipfile as _zip
    buf = _io.BytesIO()
    with _zip.ZipFile(buf, "w", _zip.ZIP_DEFLATED) as z:
        for name in sorted(os.listdir(NFT_DIR)):
            z.write(os.path.join(NFT_DIR, name), arcname=name)
    return buf.getvalue()

def send_nft(chat):
    if not charge_feature(chat, "nft"):
        return
    if not feature_on("assets"):
        return send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।")
    text = ("🖼️ Binance NFT — mint প্যাকেজ + গাইড\n\n"
            "নিচের ZIP-এ আছে: ধাপে ধাপে গাইড, metadata টেমপ্লেট, চেকলিস্ট।\n"
            "ছবি বানাতে: /image তোমার বর্ণনা — তারপর ফুল-কোয়ালিটি ফাইলটা ডাউনলোড করে নাও।\n\n"
            "⚠️ পরিষ্কার কথা: আমি mint করি না, তোমার টাকা/BNB খরচ করি না, "
            "wallet-এর seed phrase/API key কখনো চাইবো না — কাউকে দিও না। "
            "Mint করতে নিজের Binance অ্যাকাউন্টে নিজেকেই করতে হবে, mint ফি "
            "(BNB) লাগতে পারে আর NFT বিক্রি হবেই এমন গ্যারান্টি নেই। "
            "শুধু নিজের তৈরি ছবি/আর্ট ব্যবহার করো, অন্যের কপিরাইট কাজ নয়।")
    send_text(chat, text, reply_markup={"inline_keyboard": [
        [{"text": "🖼 NFT-র ছবি বানাও", "callback_data": "image"},
         {"text": "💎 Assets", "callback_data": "assets"}],
        [{"text": "🌐 সব ফিচার", "callback_data": "menu"}]]})
    try:
        api("sendDocument", {"chat_id": chat,
            "caption": "📥 Binance NFT mint প্যাকেজ (গাইড + metadata + চেকলিস্ট)"},
            files={"document": ("mahadi-ai-binance-nft-package.zip",
                                nft_package_bytes(), "application/zip")})
    except Exception as e:
        log.warning("nft package send %s", e)
        send_text(chat, "প্যাকেজ ফাইলটা পাঠাতে সমস্যা হলো, আবার /nft দাও।")

# ---------- 🎨 Voice + skill file -> 2D animation cartoon (agent) ----------
# Skill files are read as TEXT ONLY (style hints). Uploaded code is
# NEVER executed. Installed custom skills are indexed in skills.json
# (build_skills_index.py) and usable via /skills.
SKILLS_FILE = os.path.join(BASE, "skills.json")
def load_skills():
    d = _loadj(SKILLS_FILE, {})
    return d.get("skills", []) if isinstance(d, dict) else []
def _skill_by_id(sid):
    return next((x for x in load_skills() if x["id"] == sid), None)
def send_skills(chat, query=""):
    skills = load_skills()
    if not skills:
        send_text(chat, "🧩 Skills তালিকা এখনো তৈরি হয়নি।"); return
    q = (query or "").strip().lower()
    if q:
        hits = [x for x in skills if q in (x["id"]+" "+x["name"]+" "+x["desc"]).lower()][:12]
        if not hits:
            send_text(chat, f"🧩 '{query}' দিয়ে কোনো skill পেলাম না। /skills দিলে পুরো তালিকা দেখবে।"); return
        rows = [[{"text": "🧩 "+x["name"][:48], "callback_data": "skill:"+x["id"]}] for x in hits]
        send_text(chat, f"🧩 '{query}' — {len(hits)}টা skill পেলাম, একটায় চাপ দাও:",
                  reply_markup={"inline_keyboard": rows}); return
    from collections import Counter
    cats = Counter(x["cat"] for x in skills)
    rows = [[{"text": f"{c} ({n})", "callback_data": "skillcat:"+c}] for c, n in cats.items()]
    rows.append([{"text": "🎨 2D কার্টুন বানাও (voice+skill)", "callback_data": "cartoon"}])
    send_text(chat, f"🧩 আমার মোট {len(skills)}টা custom skill আছে।\n"
                    "ক্যাটাগরিতে চাপ দিয়ে skill বেছে নাও, তারপর শুধু প্রম্পট লেখো — "
                    "আমি সেই skill অনুযায়ী কাজ করবো।\n"
                    "খুঁজতে লেখো: /skills cartoon  বা  /skills voice",
              reply_markup={"inline_keyboard": rows})
def send_skill_cat(chat, cat):
    items = [x for x in load_skills() if x["cat"] == cat][:24]
    rows = [[{"text": "🧩 "+x["name"][:48], "callback_data": "skill:"+x["id"]}] for x in items]
    rows.append([{"text": "⬅️ সব ক্যাটাগরি", "callback_data": "skills"}])
    send_text(chat, f"{cat} — skill বেছে নাও:", reply_markup={"inline_keyboard": rows})
def send_skill_detail(chat, sid):
    x = _skill_by_id(sid)
    if not x: send_skills(chat); return
    lines = [f"🧩 {x['name']}", f"ক্যাটাগরি: {x['cat']}"]
    if x.get("desc"): lines.append(x["desc"])
    if x.get("needs"): lines.append("⚠️ "+x["needs"]+" — বটে সরাসরি নাও চলতে পারে, তবে পরিকল্পনা/prompt বানিয়ে দেবো।")
    rows = []
    if x.get("feature") and x["feature"] in ACTION_INFO:
        rows.append([{"text": "▶️ বটে এই ফিচার চালাও: "+ACTION_INFO[x["feature"]][0],
                      "callback_data": "act:"+x["feature"]}])
    rows.append([{"text": "✍️ এই skill দিয়ে কাজ করাও", "callback_data": "skilluse:"+sid}])
    rows.append([{"text": "⬅️ Skills তালিকা", "callback_data": "skills"}])
    send_text(chat, "\n".join(lines), reply_markup={"inline_keyboard": rows})
def run_skill_prompt(chat, sid, arg):
    if not charge_feature(chat, "skilluse"):
        return
    x = _skill_by_id(sid) or {"name": sid, "desc": ""}
    typing(chat)
    prompt = (f"তুমি Mahadi Ai এজেন্ট। নিচের skill অনুযায়ী কাজটা করে দাও।\n"
              f"Skill: {x['name']}\nSkill-এর কাজ: {x.get('desc','')}\n\n"
              f"ব্যবহারকারীর চাহিদা: {arg}\n\n"
              "নিয়ম: ব্যবহারকারীর ভাষাতেই, এক ভাষায়, ধাপে ধাপে, ব্যবহারযোগ্য ফলাফল দাও "
              "(স্ক্রিপ্ট/prompt/পরিকল্পনা যা লাগে)। যেটা বটে সরাসরি করা যায় না "
              "(paid API key/বাইরের টুল লাগে) সেটা সৎভাবে বলে বিকল্প পথ দাও। "
              "ভুল তথ্য বানাবে না।")
    target = detect_user_language(arg or "", default="bn")
    msgs = [{"role":"system","content":SYSTEM+" "+_lang_instruction(target)},
            {"role":"user","content":prompt+"\n\n"+_lang_instruction(target)}]
    out = ai_complete(msgs)  # Gemini brain first
    if out:
        out = proofread_text(out, request=arg, kind="skill", target=target) or out
        out = _enforce_language(out, target, msgs, prompt, kind="skill")
    if not out:
        out = local_reply(arg) if target=="bn" else _fallback_reply(target)
    send_result(chat, "prompt", arg, fix_text(out))
    pending_skill[chat] = sid
    send_text(chat, f"🧩 '{x['name']}' skill চালু আছে — আবার প্রম্পট লিখলেই এই skill দিয়ে কাজ করবো।",
              reply_markup=action_keyboard("cartoon"))
def cartoon_status(chat):
    job = cartoon_jobs.get(chat, {})
    have_v = "✅" if job.get("voice") else "⬜"
    have_s = "✅" if job.get("skill") else "⬜"
    rows = []
    if job.get("voice"):
        rows.append([{"text": "🎬 এখনই কার্টুন বানাও", "callback_data": "cartoon:make"}])
    rows.append([{"text": "🧩 আমার Skills দেখো", "callback_data": "skills"},
                 {"text": "❌ বাতিল", "callback_data": "act:cancel"}])
    send_text(chat, f"🎨 2D কার্টুন — {have_v} ভয়েস  {have_s} skill ফাইল"
                    + (f" ({job.get('skill_name','')})" if job.get("skill_name") else "")
                    + "\n" + ("দুটোই পেয়েছি, বানাচ্ছি... 🎬" if job.get("voice") and job.get("skill")
                              else "ভয়েস পেয়েছি। skill ফাইল দিলে সেই স্টাইলে বানাবো, না দিলে বাটনে চাপ দাও — ডিফল্ট স্টাইলে বানাবো।" if job.get("voice")
                              else "skill পেয়েছি। এখন তোমার ভয়েস/অডিও পাঠাও।" if job.get("skill")
                              else "ভয়েস আর skill ফাইল পাঠাও (যেকোনো 순서ে)।"),
              reply_markup={"inline_keyboard": rows})
def cartoon_receive_voice(chat, file_id, caption=""):
    data = download_file(file_id)
    if len(data) > 20*1024*1024:
        send_text(chat, "ভয়েস ফাইলটা ২০MB-এর বেশি, বট ডাউনলোড করতে পারে না। ছোট করে পাঠাও।"); return
    job = cartoon_jobs.setdefault(chat, {"ts": time.time()})
    job["voice"] = data; job["ts"] = time.time()
    if caption: job["script"] = caption
    pending_action[chat] = ("cartoon", time.time())
    if job.get("skill"): make_cartoon_video(chat)
    else: cartoon_status(chat)
def cartoon_receive_skill(chat, file_id, filename="", caption=""):
    import cartoon2d
    data = download_file(file_id)
    if len(data) > 10*1024*1024:
        send_text(chat, "skill ফাইলটা অনেক বড়। .md/.txt বা ছোট .zip পাঠাও।"); return
    try:
        text = cartoon2d.extract_skill_text(data, filename)
    except Exception:
        send_text(chat, "skill ফাইলটা পড়তে পারলাম না। .md/.txt/.zip পাঠাও।"); return
    if len(text.strip()) < 20:
        send_text(chat, "skill ফাইলে লেখা প্রায় নেই। SKILL.md জাতীয় ফাইল পাঠাও।"); return
    job = cartoon_jobs.setdefault(chat, {"ts": time.time()})
    job["skill"] = text; job["skill_name"] = filename or "skill"; job["ts"] = time.time()
    if caption: job["title"] = caption
    pending_action[chat] = ("cartoon", time.time())
    info = cartoon2d.parse_skill(text)
    send_text(chat, f"🧩 skill পড়লাম: {filename or 'skill'} — স্টাইল: {info['setting']}, "
                    f"রেশিও {info['ratio']}, ক্যাপশন {'চালু' if info['captions'] else 'বন্ধ'}।"
                    "\n⚠️ নিরাপত্তা: skill ফাইলের code চালাই না, শুধু স্টাইলের লেখা পড়ি।")
    if job.get("voice"): make_cartoon_video(chat)
    else: cartoon_status(chat)
def make_cartoon_video(chat):
    import cartoon2d
    job = cartoon_jobs.get(chat, {})
    if not job.get("voice"):
        cartoon_status(chat); return
    if not charge_feature(chat, "cartoon"):
        return
    typing(chat, "upload_video")
    send_text(chat, "🎨 এজেন্ট কাজ শুরু করেছে:\n১) ভয়েস শুনে লেখা বের করছি\n"
                    "২) skill অনুযায়ী সিন/রঙ সাজাচ্ছি\n৩) 2D অ্যানিমেশন রেন্ডার করছি — একটু অপেক্ষা করো...")
    transcript = job.get("script") or ""
    if not transcript:
        try: transcript = transcribe_voice(job["voice"]) or ""
        except Exception: transcript = ""
    try:
        vid, secs, info = cartoon2d.make_cartoon(
            job["voice"], job.get("skill", ""), transcript, job.get("title", ""))
    except Exception as e:
        log.warning("cartoon render %s", e)
        feature_refund(chat, "cartoon")
        send_text(chat, "কার্টুন বানাতে সমস্যা হলো। 🎟️ ২০ ক্রেডিট ফেরত দেওয়া হয়েছে। ভয়েসটা MP3/OGG/WAV করে আবার পাঠাও (৩ মিনিটের মধ্যে)।")
        return
    cap = (f"🎨 {info['title']} — 2D কার্টুন ভিডিও ({info['width']}×{info['height']}, {secs:.0f} সেকেন্ড)\n"
           "চরিত্র হাঁটে/হাত নাড়ে, মুখ তোমার ভয়েসের সাথে নড়ে, সিন বদলায়, বাংলা ক্যাপশন আছে।\n"
           "⚠️ এটা code-drawn 2D অ্যানিমেশন — Veo/Pixar-মানের 3D নয়।")
    api("sendVideo", {"chat_id": chat, "supports_streaming": "true",
                      "width": info["width"], "height": info["height"],
                      "caption": safe_truncate(cap, 900)},
        files={"video": ("mahadi-ai-cartoon.mp4", vid, "video/mp4")})
    api("sendDocument", {"chat_id": chat, "caption": "📥 ফুল কোয়ালিটি কার্টুন ভিডিও"},
        files={"document": ("mahadi-ai-cartoon.mp4", vid, "video/mp4")})
    cartoon_jobs.pop(chat, None)
    _again(chat, "cartoon")


def run_action(chat, action, arg):
    arg = (arg or "").strip()
    if not arg:
        set_pending(chat, action); return
    feat = ACTION_FEATURE.get(action)
    if feat and not feature_on(feat):
        send_text(chat, "❌ এই ফিচারটা এখন বন্ধ আছে।"); return
    # Per-feature credit cost (good features more, weak less/free).
    # Flow Video pays its own per-second credits; cartoon is charged
    # when the video actually renders; clip when a clip is made;
    # translate when a translation is produced.
    if action not in ("cartoon", "flowvideo", "grokvideo", "clip", "translate", "promo", "broadcast", "qr"):
        if not charge_feature(chat, action):
            pending_action[chat] = (action, time.time()); return
    if action == "cartoon":
        job = cartoon_jobs.setdefault(chat, {"ts": time.time()})
        job["script"] = arg; job["ts"] = time.time()
        pending_action[chat] = ("cartoon", time.time())
        send_text(chat, "📝 স্ক্রিপ্ট/টাইটেল নিলাম। এখন 🎙 ভয়েস পাঠাও, আর চাইলে 🧩 skill ফাইলও পাঠাও — দুটো পেলেই কার্টুন বানাবো।",
                  reply_markup={"inline_keyboard": [[{"text": "🧩 আমার Skills","callback_data":"skills"},
                                                      {"text": "❌ বাতিল","callback_data":"act:cancel"}]]})
        return
    if action == "image":
        send_image_prompt(chat, extract_image_intent(arg) or arg)
    elif action == "vids":
        send_vids_video(chat, arg)
    elif action == "flowvideo":
        job = flow_jobs.get(chat) or {}
        send_flow_video(chat, prompt=arg, images=job.get("images") or None)
    elif action == "grokvideo":
        send_grok_video(chat, prompt=arg)
    elif action == "voice":
        first, _, rest = arg.partition(" ")
        model = VOICE_ALIASES.get(first.strip().lower())
        if model and rest.strip():
            set_voice_model(chat, model); send_voice(chat, rest.strip(), model)
        else:
            send_voice(chat, arg, get_voice_model(chat))
    elif action == "translate":
        code = pending_translate_target.pop(chat, None)
        if code: send_translation(chat, arg, code)
        else: send_translate_menu(chat, arg); return  # language button finishes it
    elif action in ("caption", "script", "title", "hashtag", "story", "study", "quiz", "prompt", "keyword", "code"):
        prompts = {
         "caption": f"বিষয়: {arg}\nYouTube/Facebook-এর জন্য ঠিক ৩টা আকর্ষণীয় বাংলা ক্যাপশন লেখো। প্রতিটা আলাদা লাইনে, নম্বর দিয়ে (১. ২. ৩.), প্রতিটার শেষে মানানসই ১টা ইমোজি। শেষে আলাদা লাইনে ৮-১০টা হ্যাশট্যাগ দাও। ক্যাপশন যেন কৌতূহল জাগায়, কিন্তু মিথ্যা প্রতিশ্রুতি নয়।",
         "script": f"বিষয়: {arg}\n৬০ সেকেন্ডের বাংলা ভিডিওর ভয়েসওভার স্ক্রিপ্ট লেখো (প্রায় ১৩০-১৫০ শব্দ, মুখে বলার মতো সহজ ভাষায়)। কাঠামো: [০-৫ সেকেন্ড হুক — প্রথম লাইনেই চমক/প্রশ্ন] [৫-২৫ সেকেন্ড গল্পের শুরু ও সমস্যা] [২৫-৪৫ সেকেন্ড আসল মোড়/মজার অংশ, সংলাপসহ] [৪৫-৬০ সেকেন্ড পাঞ্চলাইন/শিক্ষা + ফলো করার আহ্বান]। প্রতিটা অংশের আগে সময়ের লেবেল দাও।",
         "title": f"বিষয়: {arg}\nYouTube-এর জন্য ঠিক ৫টা আকর্ষণীয় বাংলা টাইটেল দাও, নম্বর দিয়ে (১-৫)। প্রতিটা ছোট (৬-১০ শব্দ), কৌতূহল জাগানো, শেষে মানানসই ইমোজি। ৫টা যেন ৫ রকম স্টাইলে হয়: প্রশ্ন, চমক, সংখ্যা, আবেগ, রহস্য।",
         "hashtag": f"বিষয়: {arg}\nএই ভিডিওর জন্য ঠিক ১৫টা হ্যাশট্যাগ দাও এক লাইনে, বাংলা ও ইংরেজি মিশিয়ে, বিষয়ের সাথে সরাসরি সম্পর্কিত। শুধু হ্যাশট্যাগগুলোই দাও, আর কিছু নয়।",
         "story": f"বিষয়: {arg}\nএই বিষয়ে একটা সুন্দর, সম্পূর্ণ বাংলা গল্প লেখো (৩৫০-৫০০ শব্দ)। কাঠামো: প্রথমে গল্পের একটা সুন্দর শিরোনাম দাও 📖 দিয়ে। তারপর — আকর্ষণীয় শুরু (জায়গা ও চরিত্রের ছবি ফুটিয়ে তোলো), মাঝখানে সমস্যা/বাধা ও আবেগঘন মুহূর্ত, স্বাভাবিক সংলাপ, একটা ছোট মোড়, আর শেষে তৃপ্তিদায়ক সমাপ্তি। শেষ লাইনে 'শিক্ষা:' দিয়ে গল্পের শিক্ষাটা এক বাক্যে দাও। ভাষা সহজ কিন্তু সাহিত্যিক, ছবির মতো বর্ণনা দাও।",
         "study": f"বিষয়: {arg}\nআলিম পর্যায়ের ছাত্রের জন্য সহজ ও সুন্দর বাংলায় বুঝিয়ে দাও। কাঠামো: ১) মূল ধারণা সহজ ভাষায় ২) ধাপে ধাপে ব্যাখ্যা, বাস্তব উদাহরণসহ ৩) 'মনে রাখো' — পরীক্ষার জন্য গুরুত্বপূর্ণ পয়েন্টগুলো বুলেটে ৪) শেষে নিজেকে যাচাই করার ২টা ছোট প্রশ্ন।",
         "quiz": f"বিষয়: {arg}\nবাংলায় ঠিক ৫টা MCQ কুইজ বানাও। প্রতিটা প্রশ্নের নম্বর দাও (১-৫), অপশন ক) খ) গ) ঘ) আলাদা লাইনে। প্রশ্ন যেন সত্যিই বিষয়টা যাচাই করে, অপশনগুলো বিশ্বাসযোগ্য হয়। সব শেষে আলাদা অংশে '✅ উত্তর:' দিয়ে উত্তরগুলো দাও।",
         "prompt": (f"ব্যবহারকারীর চাহিদা: {arg}\nতুমি একজন expert prompt engineer। এই চাহিদার জন্য সবচেয়ে সুন্দর, কার্যকর prompt বানাও। "
                    "নিয়ম: ১) ব্যবহারকারী ভাষা বললে (english/hindi/urdu/arabic/বাংলা ইত্যাদি) সেই ভাষায় দাও; না বললে প্রথমে 🇧🇩 বাংলা prompt, তারপর 🇬🇧 English prompt — দুটোই দাও। "
                    "২) ছবির prompt হলে: বিষয়, পরিবেশ, আলো, ক্যামেরা অ্যাঙ্গেল, স্টাইল, রঙ, aspect ratio (9:16/16:9), quality শব্দ যোগ করো। "
                    "৩) ভিডিওর prompt হলে: দৃশ্য, চরিত্রের নড়াচড়া, ক্যামেরা মুভমেন্ট, সংলাপ/শব্দ, সময় (৮ সেকেন্ড), স্টাইল যোগ করো। "
                    "৪) গল্প/স্ক্রিপ্ট/লেখার prompt হলে: ভূমিকা (role), বিষয়, টোন, দৈর্ঘ্য, কাঠামো, শেষটা কেমন হবে — সব নির্দিষ্ট করে দাও। "
                    "৫) প্রতিটা prompt আলাদা অংশে, কপি করে সরাসরি ব্যবহার করার মতো করে দাও। শেষে ২টা ছোট variation-এর আইডিয়া দাও।"),
         "keyword": f"বিষয়: {arg}\nYouTube ভিডিওর জন্য সেরা ২০টা keyword/tag দাও। নিয়ম: প্রথম লাইনে '🔑 Keyword:' তারপর সব keyword কমা (,) দিয়ে এক লাইনে, বাংলা ও ইংরেজি মিশিয়ে, বিষয়ের সাথে সরাসরি সম্পর্কিত, মানুষ যেভাবে সার্চ করে সেভাবে (long-tailসহ)। আর কিছু লিখো না।",
         "code": f"চাহিদা: {arg}\nতুমি একজন expert programmer। এই চাহিদার সম্পূর্ণ, চালানো যায় এমন code লেখো। নিয়ম: ১) ভাষা বলা থাকলে সেই ভাষায়, না থাকলে Python-এ। ২) প্রথম লাইনে '💻 তোমার Code:' তারপর শুধু code, মাঝে দরকারি জায়গায় ছোট বাংলা comment। ৩) শেষে '▶️ চালাতে:' দিয়ে এক লাইনে কীভাবে চালাবে বলো। অপ্রয়োজনীয় ব্যাখ্যা দিও না।"}
        typing(chat); send_result(chat, action, arg, ai_task(prompts[action], kind=action, arg=arg))
    elif action == "clip":
        link = extract_link(arg)
        if link and is_youtube_link(link):
            ask_clip_link_confirm(chat, link, arg.replace(link, " "))
        elif link:
            send_text(chat, "✂️ এখন শুধু নিজের ভিডিও ফাইল আর নিজের/অনুমতি থাকা YouTube লিংক ক্লিপ করা যায়। "
                            "নিজের ভিডিওটা ফাইল হিসেবে পাঠাও, ক্যাপশনে সময় লেখো: 0:10-0:25")
            pending_action[chat] = ("clip", time.time())
        elif chat in pending_clip_file:
            fid, _ts = pending_clip_file.pop(chat)
            clip_own_video(chat, fid, arg)
        else:
            send_text(chat, "✂️ নিজের ভিডিওটা পাঠাও (ক্যাপশনে সময়: 0:10-0:25), "
                            "অথবা নিজের/অনুমতি থাকা YouTube লিংক + সময় লেখো।")
            pending_action[chat] = ("clip", time.time())
        return
    elif action == "deepsearch":
        deep_search(chat, arg)
    elif action == "socialsearch":
        social_search(chat, arg)
    elif action == "weather":
        typing(chat)
        try: send_text(chat, weather(arg))
        except Exception: send_text(chat, "আবহাওয়া আনতে সমস্যা হলো। শহরের নাম ইংরেজিতে লেখো — যেমন: Dhaka")
    elif action == "prayer":
        typing(chat)
        try: send_text(chat, prayer(arg))
        except Exception: send_text(chat, "নামাজের সময় আনতে সমস্যা হলো। শহরের নাম ইংরেজিতে লেখো — যেমন: Dhaka")
    elif action == "remind":
        send_text(chat, set_reminder(chat, arg))
    elif action == "calc":
        expr = arg.translate(str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789"))
        m = re.search(r"[0-9][0-9+\-*/().×÷^% ]*", expr)
        try: send_text(chat, calc((m.group(0) if m else expr).strip()))
        except Exception: send_text(chat, "হিসাবটা বুঝতে পারলাম না। যেমন লেখো: 25*4+10")
    elif action == "qr":
        send_qr(chat, extract_link(arg) or arg)
    elif action == "poster":
        fname, prompt = parse_font_prefix(arg)
        typing(chat, "upload_photo")
        img = _local_poster(prompt or arg, fname or get_font_pref(chat))
        api("sendPhoto", {"chat_id": chat, "caption": safe_truncate(prompt or arg, 200)},
            files={"photo": ("mahadi-ai-poster.jpg", img, "image/jpeg")})
        api("sendDocument", {"chat_id": chat, "caption": "📥 ফুল কোয়ালিটি পোস্টার (1080×1920)"},
            files={"document": ("mahadi-ai-poster-1080x1920.jpg", img, "image/jpeg")})
    elif action == "music":
        send_music(chat, arg)
    elif action == "clone_text":
        send_clone_voice(chat, arg)
    elif action == "promo":
        send_promo_result(chat, arg); clear_pending(chat); return
    elif action == "broadcast":
        if not is_admin(chat): send_text(chat, "🔐 শুধু admin broadcast করতে পারবে।"); return
        ok = fail = 0
        for uid in list(confirmed_users):
            try: send_text(uid, arg); ok += 1
            except Exception: fail += 1
        send_text(chat, f"📢 Broadcast শেষ: সফল {ok}, ব্যর্থ {fail}")
    else:
        typing(chat); send_text(chat, ai_reply(chat, arg)); return
    if action in RESULT_NAMES or action in ("deepsearch","socialsearch"):
        pending_action[chat] = (action, time.time()); return
    _again(chat, action)

def start_frames(chat):
    frames_by_chat[chat] = []; collecting.add(chat)
    frames_caption_by_chat.pop(chat, None); clear_pending(chat)
    send_text(chat, "🎞 স্লাইডশো চালু ✅\nছবিগুলো একটা একটা করে পাঠাও। শেষ হলে নিচের বাটনে চাপ দাও, অথবা শুধু লেখো: শেষ",
              reply_markup={"inline_keyboard": [[{"text": "🎬 ভিডিও বানাও", "callback_data": "makevideo"},
                                                  {"text": "❌ বাতিল", "callback_data": "act:cancel"}]]})

def finish_frames(chat, caption=None):
    frames = frames_by_chat.get(chat, []); collecting.discard(chat)
    if len(frames) < 2:
        send_text(chat, "কমপক্ষে ২টি ছবি লাগবে। ছবি পাঠাও, শেষ হলে বাটনে চাপ দাও।",
                  reply_markup={"inline_keyboard": [[{"text": "🎬 ভিডিও বানাও", "callback_data": "makevideo"}]]})
        collecting.add(chat); return
    if not charge_feature(chat, "frames"):
        collecting.add(chat); return
    cap = caption or frames_caption_by_chat.pop(chat, None)
    typing(chat, "upload_video"); send_text(chat, "🎬 সুন্দর ভিডিও বানাচ্ছি... (🎟️ ৮ ক্রেডিট)")
    try:
        vid = frames_to_video(frames, caption=cap, font_name=get_font_pref(chat))
    except Exception:
        feature_refund(chat, "frames"); raise
    api("sendVideo", {"chat_id": chat, "supports_streaming": "true", "width": 1080, "height": 1920,
                      **({"caption": safe_truncate(cap, 200)} if cap else {})},
        files={"video": ("mahadi-ai.mp4", vid, "video/mp4")})
    frames_by_chat[chat] = []

def send_users(chat):
    users = _loadj(USERS_FILE, {}); lines = [f"👥 Users ({len(users)}):"]
    for uid, u in list(users.items())[-30:]:
        nm = " ".join(x for x in [u.get("first_name"), u.get("last_name")] if x) or u.get("username") or "—"
        lines.append(f"• {uid} {nm} {'✅' if int(uid) in confirmed_users else '⏳'} msgs:{u.get('messages',0)}")
    send_text(chat, "\n".join(lines), reply_markup=admin_keyboard())


def handle(msg):
    chat = msg["chat"]["id"]
    # Photo/video captions arrive in msg["caption"], not msg["text"] —
    # reading only "text" silently dropped Bangla captions on photos.
    photo_caption = fix_text(msg.get("caption") or "").strip()
    text = fix_text(msg.get("text") or "").strip() or photo_caption
    is_new_user = str(chat) not in _loadj(USERS_FILE,{}) and chat not in confirmed_users
    record_user(msg)
    cfg=load_settings()
    if chat in cfg.get("banned_users",[]) and not is_admin(chat):
        return
    if cfg.get("maintenance") and not is_admin(chat):
        send_text(chat, cfg.get("maintenance_text") or "🛠 বট আপডেট হচ্ছে।"); return
    # --- admin-only management commands (Mahadi can add features later himself) ---
    if text.startswith(("/addcmd","/delcmd","/cmdtoggle","/cmds","/features","/toggle","/settings","/setwelcome","/sethelp","/maintenance","/ban","/unban","/users")):
        if not is_admin(chat): send_text(chat,"🔐 শুধু admin এটা করতে পারবে।"); return
        cmd=text.split()[0].split("@")[0].lower(); rest=text[len(text.split()[0]):].strip()
        if cmd=="/features": send_text(chat,features_text(),reply_markup=admin_keyboard())
        elif cmd=="/cmds": send_text(chat,cmds_text(),reply_markup=admin_keyboard())
        elif cmd=="/settings": send_text(chat,settings_text(),reply_markup=admin_keyboard())
        elif cmd=="/users":
            users=_loadj(USERS_FILE,{}); lines=[f"👥 Users ({len(users)}):"]
            for uid,u in list(users.items())[-30:]:
                nm=" ".join(x for x in [u.get("first_name"),u.get("last_name")] if x) or u.get("username") or "—"
                lines.append(f"• {uid} {nm} {'✅' if int(uid) in confirmed_users else '⏳'} msgs:{u.get('messages',0)}")
            send_text(chat,"\n".join(lines))
        elif cmd=="/addcmd":
            if "|" not in rest: send_text(chat,"ব্যবহার: /addcmd salam | ওয়ালাইকুম আসসালাম!\nনাম ইংরেজি ছোট অক্ষরে, তারপর | দিয়ে উত্তর। {arg} লিখলে user-এর লেখা বসবে।")
            else:
                name,resp=[x.strip() for x in rest.split("|",1)]; name=name.lstrip("/").lower()
                if not re.fullmatch(r"[a-z0-9_]{2,32}",name) or not resp: send_text(chat,"❌ নাম ২-৩২ অক্ষর ইংরেজি/সংখ্যা/_ হবে, উত্তর খালি রাখা যাবে না।")
                else:
                    cfg["custom_commands"]=[c for c in cfg.get("custom_commands",[]) if c.get("name")!=name]+[{"name":name,"response":resp,"enabled":True}]
                    save_settings(cfg); send_text(chat,f"✅ নতুন কমান্ড যোগ হলো: /{name}\nএখন যে কেউ /{name} দিলেই উত্তর পাবে।")
        elif cmd=="/delcmd":
            name=rest.lstrip("/").lower(); before=len(cfg.get("custom_commands",[]))
            cfg["custom_commands"]=[c for c in cfg.get("custom_commands",[]) if c.get("name")!=name]; save_settings(cfg)
            send_text(chat,f"🗑 /{name} মুছে দিলাম।" if len(cfg["custom_commands"])<before else f"/{name} নামে কমান্ড নেই।")
        elif cmd=="/cmdtoggle":
            name=rest.lstrip("/").lower(); found=False
            for c in cfg.get("custom_commands",[]):
                if c.get("name")==name: c["enabled"]=not c.get("enabled",True); found=True; state=c["enabled"]
            save_settings(cfg); send_text(chat,f"{'✅' if found and state else '❌'} /{name} {'চালু' if found and state else 'বন্ধ'}" if found else f"/{name} নেই।")
        elif cmd=="/toggle":
            name=rest.strip().lower()
            if name not in FEATURES: send_text(chat,features_text())
            else:
                cfg["features"][name]=not cfg["features"].get(name,True); save_settings(cfg)
                send_text(chat,f"{'✅ চালু' if cfg['features'][name] else '❌ বন্ধ'}: {FEATURES[name]}")
        elif cmd=="/setwelcome":
            cfg["welcome_text"]=rest; save_settings(cfg); send_text(chat,"✅ Welcome লেখা সেট হলো।" if rest else "✅ Welcome ডিফল্টে ফিরলো।")
        elif cmd=="/sethelp":
            cfg["help_extra"]=rest; save_settings(cfg); send_text(chat,"✅ Help-এর বাড়তি লেখা সেট হলো।")
        elif cmd=="/maintenance":
            cfg["maintenance"]=rest.lower() in ("on","1","yes","চালু"); save_settings(cfg)
            send_text(chat,f"🛠 Maintenance {'ON — সাধারণ user ঢুকতে পারবে না' if cfg['maintenance'] else 'OFF — বট সবার জন্য খোলা'}")
        elif cmd in ("/ban","/unban"):
            try: uid=int(rest.split()[0])
            except Exception: send_text(chat,f"ব্যবহার: {cmd} TelegramID"); return
            banned=set(cfg.get("banned_users",[]))
            banned.add(uid) if cmd=="/ban" else banned.discard(uid)
            cfg["banned_users"]=sorted(banned); save_settings(cfg)
            send_text(chat,f"{'🚫 Ban করা হলো' if cmd=='/ban' else '✅ Unban করা হলো'}: {uid}")
        return
    if text.startswith("/admin"):
        if is_admin(chat): send_text(chat, admin_text(chat), reply_markup=admin_keyboard())
        else: send_text(chat, f"🔐 এই পেজ শুধু admin-এর জন্য।\nতোমার Telegram ID: {chat}\nAdmin হলে এই ID-টা Bertie-কে দাও, admin করে দেবে।")
        return
    if text.startswith("/broadcast"):
        if not is_admin(chat): send_text(chat, "🔐 শুধু admin broadcast করতে পারবে।"); return
        t=text[10:].strip()
        if not t: set_pending(chat, "broadcast"); return
        ok=fail=0
        for uid in list(confirmed_users):
            try: send_text(uid, t); ok+=1
            except Exception: fail+=1
        st=_loadj(STATS_FILE,{}); st["broadcasts"]=st.get("broadcasts",0)+1; json.dump(st,open(STATS_FILE,"w"))
        send_text(chat, f"📢 Broadcast শেষ: সফল {ok}, ব্যর্থ {fail}"); return
    _wad = msg.get("web_app_data") or {}
    if _wad.get("data"):
        try:
            _d = json.loads(_wad["data"])
        except Exception:
            _d = {}
        if isinstance(_d, dict) and _d.get("type") == "auth_done":
            after_login(chat, _d.get("email", ""))
            return
    # Entry (Mahadi 29 Dec 2026): only the start screen — links
    # above, Start button below, press enters directly. No login
    # page, no follow block. A brand-new user's first ordinary
    # message shows the start screen once; /login etc. still work
    # if typed, but are never shown/promoted.
    _entered = chat in confirmed_users or is_admin(chat)
    _pre_start_ok = (text.startswith(("/start", "/follow", "/login", "/signup",
                                      "/register", "/signin", "/otp", "/privacy"))
                     or chat in pending_login)
    if not _entered and not _pre_start_ok:
        send_start_screen(chat)
        return
    _custom=custom_command(text) if text.startswith("/") else None
    if _custom is not None:
        send_text(chat,_custom); return
    try:
        if text.startswith("/start"):
            clear_pending(chat); collecting.discard(chat)
            m=re.match(r"/start(?:@\w+)?\s+ref_(\d+)\s*$", text)
            referred=False
            if m and is_new_user:
                referred=record_referral(chat, m.group(1))
                if referred:
                    award_refer_bonus(chat)
                    referrer=int(m.group(1))
                    u=msg.get("from") or {}
                    nm=" ".join(x for x in [u.get("first_name"),u.get("last_name")] if x) or "একজন নতুন বন্ধু"
                    try: send_text(referrer, f"🎉 অভিনন্দন! {nm} তোমার রেফারেল লিংক দিয়ে Mahadi Ai বটে যোগ দিয়েছে।\n👥 তোমার মোট রেফারেল: {ref_count(referrer)} জন\nনিজের লিংক দেখতে /ref দাও।")
                    except Exception: pass
            prefix=("🎉 স্বাগতম! তুমি বন্ধুর আমন্ত্রণে Mahadi Ai-তে এসেছো। অনেক ধন্যবাদ! ❤️\n🎉 রেফার কোডের জন্য +১,০০০ টোকেন ফ্রি পেয়েছো (মজার টোকেন — টাকা নয়)।\n" if referred else "")
            send_start_screen(chat, prefix)
        elif text.startswith("/follow"):
            send_follow(chat)
        elif text.startswith(("/ref", "/referral", "/invite")) and not feature_on("ref"): send_text(chat,"❌ এই ফিচারটা এখন বন্ধ আছে।")
        elif text.startswith(("/ref", "/referral", "/invite")): send_ref(chat)
        elif text.startswith("/privacy"):
            clear_pending(chat); send_text(chat, PRIVACY_TEXT, menu=True)
        elif text.startswith("/help"):
            clear_pending(chat); send_text(chat, HELP+"\n\n"+credit_price_text()+(("\n\n"+load_settings()["help_extra"]) if load_settings().get("help_extra") else "")+(("\n\n🧩 আরও কমান্ড: "+" ".join("/"+c["name"] for c in load_settings().get("custom_commands",[]) if c.get("enabled",True))) if load_settings().get("custom_commands") else ""), menu=True)
        elif re.match(r"^/(?:nid|nidguide|nid_guide)(?:@\w+)?(?:\s|$)", text):
            # Guide only: ignore any argument entirely (never collect/echo numbers).
            send_nid_guide(chat)
        elif text.startswith(("/login", "/signin", "/otp", "/signup", "/register")):
            mode = "signup" if text.startswith(("/signup", "/register")) else "login"
            arg = re.sub(r"^/(?:login|signin|otp|signup|register)(?:@\w+)?\s*", "", text).strip()
            if "@" in arg:
                handle_login_email(chat, arg, mode=mode)
            else:
                send_login(chat, mode)
        elif text.startswith("/reset"):
            clear_pending(chat); history.pop(chat, None); send_text(chat, "ঠিক আছে, আগের কথা ভুলে গেলাম। নতুন করে শুরু করি! 😊")
        elif text.startswith(("/fonts", "/font")):
            send_font_menu(chat)
        elif text.startswith(("/imagemodels", "/imagemodel", "/models")):
            send_image_model_menu(chat)
        elif re.match(r"^/(?:vids|googlevids|beats|googlebeats)(?:@\w+)?(?:\s|$)", text):
            prompt = re.sub(r"^/(?:vids|googlevids|beats|googlebeats)(?:@\w+)?\s*", "", text).strip()
            if prompt: run_action(chat, "vids", prompt)
            else: send_vids_menu(chat)
        elif re.match(r"^/(?:flowvideo|flow|video|videomodels|videomodel|veo)(?:@\w+)?(?:\s|$)", text):
            # Old video feature removed: every old video command now
            # opens Flow Video (50-credit system) instead.
            prompt = re.sub(r"^/(?:flowvideo|flow|video|videomodels|videomodel|veo)(?:@\w+)?\s*", "", text).strip()
            if prompt and not text.startswith(("/videomodels", "/videomodel", "/veo")):
                run_action(chat, "flowvideo", prompt)
            else:
                send_flow_menu(chat)
        elif text.startswith(("/credits", "/flowcredits", "/balance")):
            send_flow_credits(chat)
        elif text.startswith(("/claim", "/daily")):
            send_flow_claim(chat)
        elif text.startswith(("/clip", "/trim", "/editvideo")):
            arg = re.sub(r"^/(?:clip|trim|editvideo)(?:@\w+)?\s*", "", text).strip()
            if not arg: set_pending(chat, "clip"); return
            run_action(chat, "clip", arg)
        elif re.match(r"^/(?:grokvideo|grok-video)(?:@\w+)?(?:\s|$)", text):
            prompt = re.sub(r"^/(?:grokvideo|grok-video)(?:@\w+)?\s*", "", text).strip()
            if prompt: run_action(chat, "grokvideo", prompt)
            else: set_pending(chat, "grokvideo")
        elif text.startswith(("/gemini", "/groq", "/grok", "/claude", "/expert", "/deepseek")):
            # Old language brains removed: every old provider command
            # now goes to the one Gemini brain, same-language gated.
            prompt = re.sub(r"^/(?:gemini|groq|grok|claude|expert|deepseek)(?:@\w+)?\s*", "", text).strip()
            if not prompt:
                send_text(chat, "🧠 Gemini এখন একমাত্র ব্রেইন — সব ভাষা, সব ফিচার আর ছবি Gemini দিয়েই হয়। পুরোনো Groq/Claude/DeepSeek ব্রেইন সরিয়ে দেওয়া হয়েছে।\nপ্রশ্নসহ লেখো: /gemini তোমার প্রশ্ন")
            elif charge_feature(chat, "chat"):
                typing(chat); send_text(chat, ai_reply(chat, prompt))
        elif text.startswith(("/music", "/song")):
            prompt = re.sub(r"^/(?:music|song)(?:@\w+)?\s*", "", text).strip()
            if not prompt: set_pending(chat, "music"); return
            run_action(chat, "music", prompt)
        elif text.startswith(("/assets", "/asset")):
            send_assets(chat)
        elif text.startswith(("/tasks", "/task")):
            send_tasks(chat)
        elif text.startswith(("/nft", "/binancenft")):
            send_nft(chat)
        elif text.startswith(("/cartoon", "/animation", "/2d")):
            arg = re.sub(r"^/(?:cartoon|animation|2d)(?:@\w+)?\s*", "", text).strip()
            if arg: run_action(chat, "cartoon", arg)
            else: set_pending(chat, "cartoon")
        elif text.startswith(("/skills", "/skill")):
            arg = re.sub(r"^/skills?(?:@\w+)?\s*", "", text).strip()
            send_skills(chat, arg)
        elif text.startswith("/poster") and not feature_on("poster"):
            send_text(chat,"❌ এই ফিচারটা এখন বন্ধ আছে।")
        elif text.startswith("/poster"):
            prompt = text[7:].strip()
            fname, prompt = parse_font_prefix(prompt)
            if not prompt: set_pending(chat, "poster"); return
            run_action(chat, "poster", text[7:].strip())
        elif text.startswith("/image") and not feature_on("image"):
            send_text(chat,"❌ এই ফিচারটা এখন বন্ধ আছে।")
        elif text.startswith("/image"):
            prompt = re.sub(r"^/image(?:@\w+)?\s*", "", text).strip()
            if not prompt: set_pending(chat, "image"); return
            run_action(chat, "image", prompt)
        elif text.startswith("/frames"):
            start_frames(chat)
        elif text.startswith("/makevideo"):
            finish_frames(chat, text[len("/makevideo"):].strip() or None)
        elif msg.get("document") and (
              get_pending(chat) == "cartoon"
              or re.search(r"skill|কার্টুন|cartoon|animation", photo_caption, re.I)
              or (msg["document"].get("file_name") or "").lower().endswith((".md", ".zip"))):
            doc = msg["document"]; fname = doc.get("file_name") or ""
            mime = doc.get("mime_type") or ""
            if mime.startswith("audio/") or fname.lower().endswith((".mp3",".ogg",".wav",".m4a",".opus")):
                cartoon_receive_voice(chat, doc["file_id"], photo_caption)
            elif fname.lower().endswith((".md",".txt",".zip",".json",".yaml",".yml")) or mime.startswith("text/"):
                cartoon_receive_skill(chat, doc["file_id"], fname, photo_caption)
            else:
                send_text(chat, "🎨 কার্টুনের জন্য 🎙 ভয়েস/অডিও অথবা 🧩 skill ফাইল (.md/.txt/.zip) পাঠাও।")
        elif (msg.get("photo") or msg.get("video") or msg.get("animation")
              or msg.get("document")) and (
              get_pending(chat) == "qr"
              or re.search(r"\bqr\b|কিউআর", photo_caption, re.I)):
            # Gallery picture/video/file -> QR. QR encodes the caption
            # link (or bot link); picture/thumbnail sits in the centre.
            center = None; kind = "ফাইল"
            try:
                if msg.get("photo"):
                    kind = "ছবি"
                    center = download_file(msg["photo"][-1]["file_id"])
                elif msg.get("video") or msg.get("animation"):
                    kind = "ভিডিও"
                    thumb = (msg.get("video") or msg.get("animation")).get("thumbnail") or {}
                    if thumb.get("file_id"):
                        center = download_file(thumb["file_id"])
                else:
                    doc = msg["document"]; kind = doc.get("file_name") or "ফাইল"
                    if (doc.get("mime_type") or "").startswith("image/"):
                        center = download_file(doc["file_id"])
            except Exception as e:
                log.warning("qr media download %s", e)
            link = extract_link(photo_caption)
            if link:
                send_qr(chat, link, center,
                        f"🖼 তোমার {kind} QR-এর মাঝখানে বসানো হয়েছে।")
            else:
                send_qr(chat, "https://t.me/mahadiai_bot", center,
                        f"🖼 তোমার {kind} QR-এর মাঝখানে বসানো হয়েছে।\n"
                        "⚠️ QR-এর ভিতরে বড় ছবি/ভিডিও রাখা যায় না — স্ক্যানে লিংক খোলে। "
                        "নিজের ছবি/ভিডিওর লিংক চাইলে ছবির ক্যাপশনে সেই লিংকটা লিখে আবার পাঠাও।")
            _again(chat, "qr")
        elif msg.get("video") or msg.get("animation") or (
                msg.get("document") and (msg["document"].get("mime_type") or "").startswith("video/")):
            media = msg.get("video") or msg.get("animation") or msg["document"]
            fid = media["file_id"]
            cap = photo_caption
            if get_pending(chat) == "flowvideo":
                try:
                    vdata = download_file(fid)
                except Exception:
                    send_text(chat, "⚠️ ভিডিওটা নামাতে পারলাম না (বড় ফাইল হতে পারে)। "
                              "ছোট ভিডিও পাঠাও।", reply_markup=flow_studio_keyboard(chat))
                    return
                send_flow_video(chat, prompt=cap or "Continue this scene naturally.",
                                video_data=vdata)
                return
            if get_pending(chat) == "clip" or re.search(
                    r"clip|trim|edit|ক্লিপ|কাট|এডিট|\d+\s*[:\-]\s*\d+", cap, re.I):
                clip_own_video(chat, fid, cap)
            else:
                pending_clip_file[chat] = (fid, time.time())
                pending_action[chat] = ("clip", time.time())
                send_text(chat, "🎬 ভিডিও পেয়েছি! ✂️ কোন অংশটা কাটবো সময় লেখো — যেমন: 0:10-0:25\n"
                                "চাইলে সাথে লেখো: 9:16 (Shorts), mute (শব্দ বন্ধ), speed 1.5\n"
                                "পুরোটা এডিট চাইলে লেখো: পুরো 9:16\nকোনো ওয়াটারমার্ক যোগ হবে না।",
                          reply_markup=action_keyboard("clip"))
        elif msg.get("photo"):
            data = download_file(msg["photo"][-1]["file_id"])
            if chat in collecting:
                frames_by_chat.setdefault(chat, []).append(data)
                if photo_caption:
                    frames_caption_by_chat[chat] = photo_caption
                send_text(chat, f"✅ ফ্রেম {len(frames_by_chat[chat])} যোগ হলো। আরও ছবি পাঠাও, শেষ হলে বাটনে চাপ দাও অথবা লেখো: শেষ",
                          reply_markup={"inline_keyboard": [[{"text": "🎬 ভিডিও বানাও", "callback_data": "makevideo"},
                                                              {"text": "❌ বাতিল", "callback_data": "act:cancel"}]]})
            elif get_pending(chat) == "grokvideo":
                send_grok_video(chat, prompt=photo_caption or "", image_data=data)
            elif get_pending(chat) == "flowvideo":
                st = flow_settings(chat); mode = st["mode"]
                if mode in ("frames", "ingredients"):
                    job = flow_jobs.setdefault(chat, {"images": [], "mode": mode})
                    job["images"] = (job.get("images") or []) + [data]
                    need = 2 if mode == "frames" else 6
                    if photo_caption or len(job["images"]) >= need:
                        send_flow_video(chat, prompt=photo_caption or "",
                                        images=job["images"])
                    else:
                        send_text(chat, f"✅ ছবি {len(job['images'])} নিলাম। "
                                  + ("এবার শেষ ফ্রেমের ছবি পাঠাও।" if mode == "frames"
                                     else "আরও রেফারেন্স ছবি পাঠাও (সর্বোচ্চ ৬টা), "
                                          "শেষ হলে বর্ণনা লেখো।"),
                                  reply_markup=flow_studio_keyboard(chat))
                        pending_action[chat] = ("flowvideo", time.time())
                else:
                    send_flow_video(chat, prompt=photo_caption or "", image_data=data)
            elif get_pending(chat) == "image" or re.search(
                    r"edit|এডিট|পরিবর্তন|বদলে|বদলাও|background|ব্যাকগ্রাউন্ড|nano|ন্যানো|"
                    r"মুখ.{0,12}(একই|বদলাবে না|চেঞ্জ হবে না)|face.{0,12}(same|unchanged)|"
                    r"ছবি.{0,8}বানাও|পোশাক|dress change", photo_caption, re.I):
                send_image_edit(chat, data, photo_caption)
            else:
                # Frames-to-Video: photo -> Flow Video (10 credits).
                if send_flow_video(chat, prompt=photo_caption or "", image_data=data):
                    if get_pending(chat) == "flowvideo": _again(chat, "flowvideo")
        elif text.startswith("/app"):
            send_open_app(chat)
        elif text.startswith("/menu"):
            clear_pending(chat); collecting.discard(chat)
            send_text(chat, "🌐 Mahadi Ai Portal — ফিচারে চাপ দাও, তারপর শুধু প্রম্পট লেখো:", menu=True)
        elif text.startswith("/clone") and not feature_on("clone"):
            send_text(chat,"❌ এই ফিচারটা এখন বন্ধ আছে।")
        elif text.startswith("/clone"):
            rest = text[6:].strip()
            if rest.lower() in ("off", "reset", "delete", "মোছো", "মুছো"):
                store = _loadj(CLONE_FILE, {}); store.pop(str(chat), None)
                json.dump(store, open(CLONE_FILE, "w")); pending_clone.discard(chat)
                send_text(chat, "🗑 ক্লোন ভয়েস মুছে দিলাম। আবার করতে /clone দাও।")
            elif rest:
                run_action(chat, "clone_text", rest)
            else:
                pending_clone.add(chat)
                prof = get_clone(chat)
                extra = f"\n\n✅ আগের ক্লোন আছে (পিচ {prof['f0']} Hz)। নতুন নমুনা পাঠালে সেটা বদলে যাবে।" if prof else ""
                send_text(chat, CLONE_HELP + extra)
                if prof: pending_action[chat] = ("clone_text", time.time())
        elif text.startswith(("/voices", "/voicemodel", "/voice_model")):
            send_voice_menu(chat)
        elif text.startswith("/voice") and not feature_on("voice"):
            send_text(chat,"❌ এই ফিচারটা এখন বন্ধ আছে।")
        elif text.startswith("/voice"):
            rest = text[6:].strip()
            if not rest or rest.lower() in ("model", "models", "মডেল", "list"):
                send_voice_menu(chat)
            else:
                first, _, remainder = rest.partition(" ")
                model = VOICE_ALIASES.get(first.strip().lower())
                if model and remainder.strip():
                    set_voice_model(chat, model)
                    run_action(chat, "voice", remainder.strip())
                elif model:
                    set_voice_model(chat, model)
                    send_voice(chat, "আসসালামু আলাইকুম, আমি Mahadi Ai। এই ভয়েসটা কেমন লাগলো?", model)
                    set_pending(chat, "voice")
                else:
                    run_action(chat, "voice", rest)
        elif text.startswith(("/translate", "/languages", "/lang")):
            t = re.sub(r"^/(?:translate|languages|lang)(?:@\w+)?\s*", "", text).strip()
            if not t:
                send_translate_menu(chat)
            else:
                first, _, rest = t.partition(" ")
                code = LANG_ALIASES.get(first.strip().lower().strip(":"))
                if code and rest.strip():
                    send_translation(chat, rest.strip(), code)
                elif code:
                    pending_translate_text.pop(chat, None)
                    set_pending(chat, "translate", announce=False)
                    pending_translate_target[chat] = code
                    send_text(chat, f"✅ {TRANSLATE_LANGS[code][0]} ভাষা বেছে নিলে। এখন শুধু লেখাটা পাঠাও, সাথে সাথে অনুবাদ করবো।",
                              reply_markup=action_keyboard("translate"))
                else:
                    send_translate_menu(chat, t)
        elif text.startswith(("/caption", "/script", "/title", "/hashtag", "/story", "/study", "/quiz", "/prompt", "/promptmaker", "/keyword", "/keywords", "/code", "/deepsearch", "/deep", "/social", "/socialsearch")):
            cmd, _, arg = text.partition(" "); arg = arg.strip()
            action = cmd.lstrip("/").split("@")[0]
            if action == "promptmaker": action = "prompt"
            if action == "keywords": action = "keyword"
            if action == "deep": action = "deepsearch"
            if action == "social": action = "socialsearch"
            if not arg: set_pending(chat, action)
            else: run_action(chat, action, arg)
        elif text.startswith(("/promo","/promocode","/points","/balance")):
            cmd, _, arg = text.partition(" "); arg = arg.strip()
            action = cmd.lstrip("/").split("@")[0]
            if action in ("points","balance"): send_points(chat)
            elif not arg: set_pending(chat, "promo")
            else: send_promo_result(chat, arg)
        elif text.startswith("/tempmail") and not feature_on("tempmail"):
            send_text(chat,"❌ এই ফিচারটা এখন বন্ধ আছে।")
        elif text.startswith("/tempmail"):
            typing(chat); tempmail_new(chat)
        elif text.startswith("/inbox") and not feature_on("tempmail"):
            send_text(chat,"❌ এই ফিচারটা এখন বন্ধ আছে।")
        elif text.startswith("/inbox"):
            typing(chat); tempmail_inbox(chat)
        elif text.startswith(("/weather", "/prayer", "/remind", "/calc", "/qr")):
            cmd, _, arg = text.partition(" "); arg = arg.strip()
            action = cmd.lstrip("/").split("@")[0]
            if not arg: set_pending(chat, action)
            else: run_action(chat, action, arg)
        elif msg.get("voice") or msg.get("audio"):
            if get_pending(chat) == "cartoon" or re.search(r"কার্টুন|cartoon|animation", photo_caption, re.I):
                cartoon_receive_voice(chat, (msg.get("voice") or msg.get("audio"))["file_id"], photo_caption)
                return
            if chat in pending_clone:
                pending_clone.discard(chat)
                typing(chat, "record_voice"); send_text(chat, "🎙 তোমার গলার পিচ মাপছি...")
                data = download_file((msg.get("voice") or msg.get("audio"))["file_id"])
                profile = make_clone_profile(data)
                if not profile:
                    send_text(chat, "ভয়েসটা পরিষ্কার বুঝতে পারলাম না। ৫–১৫ সেকেন্ড পরিষ্কার করে কথা বলে আবার /clone দিয়ে পাঠাও।")
                else:
                    try:
                        res=_eleven().clone_voice(f"MahadiAi-{chat}", data)
                        if res.get("voice_id"): profile["eleven_voice_id"]=res["voice_id"]
                    except Exception as e:
                        log.warning("elevenlabs clone failed (fallback pitch): %s",e)
                    save_clone(chat, profile)
                    kind = "পুরুষের মতো ভারী" if profile["f0"] < 150 else ("মহিলার মতো" if profile["f0"] < 230 else "উঁচু/শিশুর মতো")
                    send_text(chat, f"✅ ক্লোন তৈরি! তোমার গলার পিচ: {profile['f0']} Hz ({kind})\n"
                                    "নমুনা শোনো 👇\nতারপর শুধু লেখা পাঠালেই ক্লোন ভয়েসে বলবো\n"
                                    "⚠️ এটা আনুমানিক পিচ-মেলানো ভয়েস, হুবহু তোমার গলা না।" if not profile.get("eleven_voice_id") else "💎 ElevenLabs আসল ক্লোন তৈরি হয়েছে।")
                    send_clone_voice(chat, "আসসালামু আলাইকুম, আমি তোমার ক্লোন ভয়েসে কথা বলছি। কেমন লাগলো?")
                    set_pending(chat, "clone_text")
                return
            typing(chat); send_text(chat, "🎙 ভয়েস শুনছি, লেখায় বদলাচ্ছি...")
            data = download_file((msg.get("voice") or msg.get("audio"))["file_id"])
            said = transcribe_voice(data)
            if said:
                send_text(chat, "📝 তুমি বললে: " + said)
                act = get_pending(chat)
                if act: run_action(chat, act, said)
                elif charge_feature(chat, "chat"):
                    typing(chat); send_text(chat, ai_reply(chat, said))
            else:
                send_text(chat, "ভয়েসটা ঠিকমতো শুনতে পেলাম না, আরেকবার বলো তো।")
        elif text and not text.startswith("/") and text.strip().lower() in ("বাতিল", "cancel", "থামো", "মেনু", "menu"):
            clear_pending(chat); collecting.discard(chat)
            send_text(chat, "ঠিক আছে, বাতিল করলাম। 🌐 ফিচার বেছে নাও:", menu=True)
        elif text and not text.startswith("/") and chat in collecting and text.strip().lower() in ("শেষ", "ভিডিও বানাও", "makevideo", "done", "হয়ে গেছে"):
            finish_frames(chat)
        elif text and not text.startswith("/") and hashlib.sha256(_norm_promo(text).encode()).hexdigest() in PROMO_CODE_HASHES:
            send_promo_result(chat, text)
        elif text and not text.startswith("/") and chat in pending_login:
            st = pending_login.pop(chat)
            if isinstance(st, dict) and st.get("stage") == "refer":
                refer = "" if text.strip().lower() in ("নেই", "না", "skip", "no", "-") else text.strip()
                handle_login_email(chat, st.get("email", ""), refer, st.get("mode", "signup"))
            elif "@" in text and len(text.strip().split()) == 1:
                pending_login[chat] = {"stage": "refer", "email": text.strip(),
                                       "mode": (st.get("mode") if isinstance(st, dict) else "signup")}
                send_text(chat, "🎟️ রেফার কোড থাকলে লেখো (বন্ধুর কোড, যেমন ref_123456 বা MAI-ABC123)।\nকোড না থাকলে লেখো: নেই\n" + REFER_BONUS_NOTE + "\n⚠️ পাসওয়ার্ড এখানে পাঠাবে না — পাসওয়ার্ড শুধু Mini App ফর্মে।")
            else:
                handle_login_email(chat, text, mode=(st.get("mode") if isinstance(st, dict) else "login"))
        elif text and not text.startswith("/") and chat in pending_skill and get_pending(chat) != "cartoon":
            run_skill_prompt(chat, pending_skill[chat], text)
        elif text and not text.startswith("/") and get_pending(chat):
            run_action(chat, get_pending(chat), text)
        elif text and not text.startswith("/") and chat in pending_clone and get_clone(chat):
            run_action(chat, "clone_text", text)
        elif text and not text.startswith("/") and chat in pending_translate_target:
            send_translation(chat, text, pending_translate_target.pop(chat))
        elif text and not text.startswith("/") and chat in pending_image:
            # Tapped 🖼 / chose a model / sent bare /image: this text IS
            # the image prompt — make the picture, don't chat about it.
            pending_image.discard(chat)
            if charge_feature(chat, "image"):
                send_image_prompt(chat, extract_image_intent(text) or text)
        elif text and not text.startswith("/") and extract_music_intent(text) is not None:
            prompt = extract_music_intent(text)
            if prompt:
                if charge_feature(chat, "music"):
                    send_music(chat, prompt); _again(chat, "music")
            else:
                set_pending(chat, "music")
        elif text and not text.startswith("/") and extract_image_intent(text) is not None:
            prompt = extract_image_intent(text)
            if prompt:
                if charge_feature(chat, "image"):
                    send_image_prompt(chat, prompt)
            else:
                pending_image.add(chat)
                send_text(chat, "🖼 অবশ্যই! কিসের ছবি বানাবো? বর্ণনা লেখো — যেমন: সামোসা, গ্রামের সূর্যাস্ত, a cute cat")
        elif text and _looks_nid_request(text):
            send_nid_guide(chat)
        elif text and charge_feature(chat, "chat"):
            typing(chat)
            reply = ai_reply(chat, text)
            time.sleep(min(1 + len(reply) / 90, 4))  # human-like typing pause
            typing(chat); time.sleep(0.6)
            send_text(chat, reply)
    except Exception as e:
        log.exception("handle failed")
        try: send_text(chat, "দুঃখিত, একটু সমস্যা হলো। আবার চেষ্টা করো। 🙏")
        except Exception: pass

def handle_callback(cb):
    chat = cb["message"]["chat"]["id"]; data = cb.get("data", "")
    try: api("answerCallbackQuery", {"callback_query_id": cb["id"]})
    except Exception: pass
    msgs = {"image": "🍌 Nano Banana দিয়ে ছবি বানাবো। বর্ণনা লেখো — যেমন: সামোসা, গ্রামের সূর্যাস্ত, a cute cat\n👤 মানুষের মুখ বদলাবে না। নিজের ছবি এডিট করতে ছবি পাঠিয়ে ক্যাপশনে লেখো কী বদলাবে।",
            "flowvideo": "🎬 Flow Video: বর্ণনা লেখো অথবা ছবি পাঠাও। ৫০ ক্রেডিট/দিন ফ্রি, 720p সেকেন্ডে ৩ ক্রেডিট।",
            "frames": "🎞 /frames লিখে ছবি পাঠাতে শুরু করো, শেষে /makevideo।",
            "chat": "💬 এমনি কথা লেখো, আমি উত্তর দেবো।",
            "voice": "🔊 ভয়েস মডেল বেছে নাও",
            "translate": "🌐 লেখো: /translate তোমার লেখা — তারপর ভাষা বেছে নাও",
            "caption": "✍️ লেখো: /caption ভিডিওর বিষয়",
            "script": "🎬 লেখো: /script ভিডিওর বিষয়\nআরও: /title, /hashtag",
            "study": "📚 লেখো: /study বিষয় — বুঝিয়ে দেবো\n❓ /quiz বিষয় — কুইজ খেলো",
            "story": "📖 লেখো: /story গল্পের বিষয়",
            "weather": "🌦 লেখো: /weather Dhaka",
            "prayer": "🕌 লেখো: /prayer Dhaka",
            "remind": "⏰ লেখো: /remind 5 ওষুধ খাও",
            "calc": "🧮 লেখো: /calc 25*4+10",
            "qr": "🔳 লেখো: /qr তোমার লিংক বা লেখা — অথবা 🔳 QR ফিচারে চাপ দিয়ে গ্যালারির ছবি/ভিডিও পাঠাও, ক্যাপশনে লিংক দিলে সেই লিংকের QR হবে", "tempmail": "📧", "inbox": "📥",
            "help": HELP}
    if data in ("clipok", "clipno"):
        item = pending_clip_link.pop(chat, None)
        if data == "clipno" or not item:
            send_text(chat, "ঠিক আছে, বাতিল করলাম। নিজের ভিডিও পাঠালে কেটে দেবো। ✂️", menu=True); return
        url, start, end, opts, _ts = item
        clip_youtube(chat, url, start, end, opts); return
    if data == "dl:last":
        try: send_last_download(chat)
        except Exception: send_text(chat, "ডাউনলোড পাঠাতে সমস্যা হলো, আবার চেষ্টা করো।")
        return
    if data.startswith("adm:"):
        if not is_admin(chat): send_text(chat,"🔐 শুধু admin।"); return
        what=data[4:]
        if what=="stats": send_text(chat,admin_text(chat),reply_markup=admin_keyboard())
        elif what=="features": send_text(chat,features_text(),reply_markup=admin_keyboard())
        elif what=="cmds": send_text(chat,cmds_text(),reply_markup=admin_keyboard())
        elif what=="settings": send_text(chat,settings_text(),reply_markup=admin_keyboard())
        elif what=="broadcast": set_pending(chat, "broadcast")
        elif what=="users": send_users(chat)
        return
    if data == "login_verify":
        handle_login_verify(chat); return
    if data == "login":
        if is_logged_in(chat):
            send_text(chat, "✅ তুমি লগইন করা আছো — লগইন মনে রাখা আছে, বারবার চাইবে না।",
                      reply_markup=login_keyboard())
        else:
            send_login(chat)
        return
    if data in ("login_email", "signup_email"):
        mode = "signup" if data == "signup_email" else "login"
        clear_pending(chat); pending_login[chat] = {"stage": "email", "mode": mode}
        send_text(chat, ("🆕 সাইন আপ: প্রথমে তোমার Gmail/ইমেইলটা লেখো — যেমন: name@gmail.com\nতারপর রেফার কোড চাইবো (না থাকলে 'নেই')।\n" + REFER_BONUS_NOTE + "\n⚠️ পাসওয়ার্ড এই চ্যাটে পাঠাবে না — পাসওয়ার্ড শুধু Mini App ফর্মে বসাবে।"
                         if mode == "signup" else
                         "🔐 লগইন: তোমার Gmail/ইমেইলটা লেখো — যেমন: name@gmail.com\n⚠️ পাসওয়ার্ড এই চ্যাটে পাঠাবে না — পাসওয়ার্ড শুধু Mini App ফর্মে বসাবে, OTP এখানে আসবে।"))
        return
    if data in ("start_enter", "follow_done"):
        handle_start_enter(chat); return
    if data == "follow":
        send_start_screen(chat); return
    if data == "privacy":
        send_text(chat, PRIVACY_TEXT, menu=True); return
    if chat not in confirmed_users and not is_admin(chat) and not data.startswith("adm:"):
        # Old menu buttons before pressing Start: show start screen.
        send_start_screen(chat); return
    if data.startswith("imgmodel:"):
        set_image_pref(chat, "nanobanana")
        send_text(chat, "✅ ছবির মডেল শুধু 🍌 Nano Banana — অন্য মডেল সরিয়ে দেওয়া হয়েছে।\n"
                        "এখন শুধু ছবির বর্ণনা লেখো, মুখ বদলাবে না।",
                  reply_markup=image_model_keyboard(chat))
        set_pending(chat, "image", announce=False)
        return
    if data == "image":
        set_pending(chat, "image"); return
    if data == "vids":
        send_vids_menu(chat); return
    if data.startswith("vidsset:"):
        what = data.split(":", 1)[1]; st = vids_settings(chat)
        if what == "scenes":
            vids_set(chat, scenes=3 if st["scenes"] >= VIDS_MAX_SCENES else st["scenes"] + 1)
        elif what in ("voice", "music", "text"):
            vids_set(chat, **{what: not st[what]})
        send_vids_menu(chat); return
    if data == "grokvideo":
        set_pending(chat, "grokvideo"); return
    if data in ("flowvideo", "video", "videomodels") or data.startswith("vidmodel:"):
        # Old video buttons now open Flow Video Studio.
        send_flow_menu(chat); return
    if data.startswith("flowmode:"):
        mode = data.split(":", 1)[1]
        if mode in FLOW_MODES:
            flow_set(chat, mode=mode); flow_jobs.pop(chat, None)
            send_flow_menu(chat)
        return
    if data.startswith("flowset:"):
        st = flow_settings(chat); what = data.split(":", 1)[1]
        if what == "duration":
            flow_set(chat, duration=5 if st["duration"] >= 15 else st["duration"] + 5)
        elif what == "aspect":
            flow_set(chat, aspect="16:9" if st["aspect"] == "9:16" else "9:16")
        elif what == "resolution":
            order = ["360p", "720p", "1080p"]
            flow_set(chat, resolution=order[(order.index(st["resolution"]) + 1) % 3])
        send_flow_menu(chat); return
    if data == "flowcredits":
        send_flow_credits(chat); return
    if data == "flowclaim":
        send_flow_claim(chat); return
    if data.startswith("font:"):
        name = data.split(":", 1)[1]
        if name in BANGLA_FONTS:
            set_font_pref(chat, name)
            send_text(chat, f"✅ ফন্ট সেট: {BANGLA_FONTS[name]['label']}\nনমুনা পোস্টার 👇", reply_markup=font_keyboard(chat))
            try:
                img = _local_poster("আসসালামু আলাইকুম\nআমার বাংলাদেশ", name)
                api("sendPhoto", {"chat_id": chat, "caption": BANGLA_FONTS[name]["label"]}, files={"photo": ("font-sample.jpg", img, "image/jpeg")})
            except Exception: pass
            set_pending(chat, "poster")
        return
    if data == "translate":
        send_translate_menu(chat); return
    if data.startswith("tr:"):
        code = data[3:]
        if code != "all" and code not in TRANSLATE_LANGS:
            send_translate_menu(chat); return
        pending_text = pending_translate_text.get(chat)
        if pending_text:
            try: send_translation(chat, pending_text, code)
            except Exception: send_text(chat, "অনুবাদ করতে সমস্যা হলো, আবার চেষ্টা করো।")
        elif code == "all":
            set_pending(chat, "translate", announce=False)
            pending_translate_target[chat] = "all"
            send_text(chat, "🌍 সব প্রধান ভাষায় অনুবাদ করবো। এখন শুধু লেখাটা পাঠাও।",
                      reply_markup=action_keyboard("translate"))
        else:
            set_pending(chat, "translate", announce=False)
            pending_translate_target[chat] = code
            send_text(chat, f"✅ {TRANSLATE_LANGS[code][0]} ভাষা বেছে নিলে। এখন শুধু লেখাটা পাঠাও, সাথে সাথে অনুবাদ করবো।",
                      reply_markup=action_keyboard("translate"))
        return
    if data == "ref":
        send_ref(chat); return
    if data == "voice":
        send_voice_menu(chat); return
    if data == "voice_clone":
        pending_clone.add(chat); send_text(chat, CLONE_HELP); return
    if data.startswith("voice_model:"):
        model = data.split(":", 1)[1]
        if model in VOICE_MODELS:
            set_voice_model(chat, model)
            send_text(chat, f"✅ ভয়েস মডেল সেট: {VOICE_MODELS[model]['label']}\nনমুনা শোনো 👇", reply_markup=voice_keyboard(chat))
            try: send_voice(chat, "আসসালামু আলাইকুম, আমি Mahadi Ai। এই ভয়েসটা কেমন লাগলো?", model)
            except Exception: send_text(chat, "ভয়েস বানাতে সমস্যা হলো, আবার চেষ্টা করো।")
            set_pending(chat, "voice")
        return
    if data == "tempmail":
        try: tempmail_new(chat)
        except Exception: send_text(chat, "Temp Mail বানাতে সমস্যা হলো, আবার চেষ্টা করো।")
        return
    if data == "inbox":
        try: tempmail_inbox(chat)
        except Exception: send_text(chat, "Inbox দেখতে সমস্যা হলো, আবার চেষ্টা করো।")
        return
    if data == "cartoon":
        set_pending(chat, "cartoon"); return
    if data == "cartoon:make":
        make_cartoon_video(chat); return
    if data == "skills":
        send_skills(chat); return
    if data.startswith("skillcat:"):
        send_skill_cat(chat, data[9:]); return
    if data.startswith("skilluse:"):
        sid = data[9:]; x = _skill_by_id(sid)
        clear_pending(chat); pending_skill[chat] = sid
        send_text(chat, f"🧩 '{x['name'] if x else sid}' skill চালু ✅\nএখন শুধু প্রম্পট লেখো, এই skill অনুযায়ী কাজ করে দেবো।",
                  reply_markup=action_keyboard("cartoon")); return
    if data.startswith("skill:"):
        send_skill_detail(chat, data[6:]); return
    if data == "login":
        send_login(chat); return
    if data in ("login_email", "signup_email"):
        mode = "signup" if data == "signup_email" else "login"
        clear_pending(chat); pending_login[chat] = {"stage": "email", "mode": mode}
        send_text(chat, ("🆕 সাইন আপ: প্রথমে তোমার ইমেইলটা লেখো — যেমন: name@example.com\nতারপর রেফার কোড চাইবো (না থাকলে 'নেই')।\n" + REFER_BONUS_NOTE + "\n⚠️ পাসওয়ার্ড এই চ্যাটে পাঠাবে না — পাসওয়ার্ড শুধু Mini App ফর্মে বসাবে।"
                         if mode == "signup" else
                         "🔐 লগইন: তোমার ইমেইলটা লেখো — যেমন: name@example.com\n⚠️ পাসওয়ার্ড এই চ্যাটে পাঠাবে না — পাসওয়ার্ড শুধু Mini App ফর্মে বসাবে, OTP এখানে আসবে।"))
        return
    if data == "ref":
        send_ref(chat); return
    if data == "nidguide":
        send_nid_guide(chat); return
    if data == "points":
        send_points(chat); return
    if data == "assets":
        send_assets(chat); return
    if data == "tasks":
        send_tasks(chat); return
    if data == "nft":
        send_nft(chat); return
    if data == "promo":
        set_pending(chat, "promo"); return
    if data == "menu":
        clear_pending(chat); collecting.discard(chat)
        send_text(chat, "✨🌐✨ <b>Mahadi Ai Portal</b> ✨🌐✨\n"+DIVIDER+f"\n🪙 ব্যালেন্স: <b>{_bn_num(feature_balance(chat))}</b> টোকেন • 🎁 /claim = প্রতিদিন ফ্রি ক্রেডিট\n👇 ফিচারে চাপ দাও, তারপর শুধু প্রম্পট লেখো:", menu=True, parse_mode="HTML"); return
    if data == "chat":
        clear_pending(chat); collecting.discard(chat)
        send_text(chat, "✨💬 <b>AI চ্যাট চালু</b> ✅\nএমনি কথা লেখো — যে ভাষায় লিখবে, সেই ভাষাতেই উত্তর দেবো।", menu=True, parse_mode="HTML"); return
    if data == "act:cancel":
        clear_pending(chat); collecting.discard(chat); frames_by_chat[chat] = []
        send_text(chat, "ঠিক আছে, বাতিল করলাম। 🌐 ফিচার বেছে নাও:", menu=True); return
    if data.startswith("act:") and data[4:] in ACTION_INFO:
        set_pending(chat, data[4:]); return
    if data == "makevideo":
        finish_frames(chat); return
    if data == "frames":
        start_frames(chat); return
    if data in ("imagemodels",):
        send_image_model_menu(chat); return
    if data in ("fonts",):
        send_font_menu(chat); return
    if data in ACTION_INFO:  # video/caption/script/study/story/weather/prayer/remind/calc/qr...
        set_pending(chat, data); return
    send_text(chat, msgs.get(data, HELP), menu=(data == "help"))

def setup_bot_profile():
    """Commands menu + Mini App button (polling main and webhook server)."""
    try:
        cmds = [{"command": c, "description": d} for c, d in [
            ("start", "✨ শুরু করো — লগইন লাগবে না"), ("menu", "🌐 সব ফিচার"), ("image", "🍌 Nano Banana ছবি বানাও"), ("frames", "স্লাইডশো"),
            ("makevideo", "ভিডিও বানাও"), ("voice", "ভয়েস (male/female/…)"), ("voices", "ভয়েস মডেল বেছে নাও"), ("clone", "ভয়েস ক্লোন করো"), ("translate", "অনেক ভাষায় অনুবাদ"), ("languages", "অনুবাদের ভাষা বেছে নাও"),
            ("imagemodels", "ছবির মডেল শুধু Nano Banana"), ("vids", "Vids সিন ভিডিও — দিনে সর্বোচ্চ ২০ (১২ ক্রেডিট)"), ("flowvideo", "Flow Video — Omni Flash (৫০ ক্রেডিট/দিন ফ্রি)"), ("grokvideo", "Grok Imagine ভিডিও (xAI paid API key লাগবে)"), ("credits", "ক্রেডিট ব্যালেন্স ও সব ফিচারের দাম"), ("claim", "প্রতিদিন ফ্রি ক্রেডিট (২০০ ফিচার + ৫০ Flow)"), ("clip", "ভিডিও এডিট/ক্লিপ (নিজের ভিডিও/YouTube)"), ("poster", "বাংলা ফন্টে পোস্টার"), ("fonts", "বাংলা ফন্ট বেছে নাও"), ("caption", "টাইটেল+হ্যাশট্যাগ"), ("script", "ভিডিও স্ক্রিপ্ট"), ("title", "টাইটেল"),
            ("deepsearch", "Deep Search — গভীর অনুসন্ধান"), ("social", "নাম/Username সার্চ (ছবি থেকে নয়)"), ("hashtag", "হ্যাশট্যাগ (কপি+ডাউনলোড)"), ("keyword", "Keyword (কপি+ডাউনলোড)"), ("code", "Code (কপি+ডাউনলোড)"), ("prompt", "Prompt Maker — সুন্দর prompt বানাও"), ("story", "গল্প (কপি+ডাউনলোড)"), ("study", "পড়া বোঝাও"), ("quiz", "কুইজ"),
            ("cartoon", "2D কার্টুন ভিডিও (voice+skill ফাইল)"), ("skills", "আমার custom skills তালিকা"), ("gemini", "Gemini ব্রেইনে উত্তর (সব ভাষা)"), ("music", "গান বানাও (Lyria/লোকাল সুর)"), ("assets", "Assets — পয়েন্ট/রেফারেল/NFT"), ("tasks", "Task options মেনু"), ("nft", "Binance NFT প্যাকেজ+গাইড"),
            ("weather", "আবহাওয়া"), ("prayer", "নামাজের সময়"), ("remind", "রিমাইন্ডার"),
            ("calc", "ক্যালকুলেটর"), ("qr", "QR কোড"), ("tempmail", "Temp Mail বানাও"), ("inbox", "মেইল/OTP দেখো"), ("ref", "রেফারেল লিংক"), ("promo", "প্রোমো কোড MAHADI5000 বসালেই ৫,০০০ কয়েন ফ্রি"), ("points", "আমার পয়েন্ট ব্যালেন্স"), ("nid", "অফিসিয়াল NID গাইড (লিংক+ধাপ)"), ("follow", "ফলো / সাবস্ক্রাইব"), ("privacy", "Privacy Policy"), ("reset", "কথা ভুলে যাও"), ("help", "সাহায্য")]]
        api("setMyCommands", {"commands": json.dumps(cmds)})
        try:
            api("setMyDescription", {"description": "✨ Mahadi Ai — তোমার অত্যাধুনিক AI এজেন্ট 🤖\n\n💬 বাংলাসহ সব ভাষায় AI চ্যাট\n🍌 Nano Banana ছবি • 🎬 Flow/Vids ভিডিও\n🔊 ভয়েস • 📖 গল্প • 🎬 স্ক্রিপ্ট • 📚 পড়াশোনা\n\n📢 চ্যানেলে জয়েন করো: https://t.me/mahadiai001\n🎟️ চ্যানেলের কোড প্রোমো সেকশনে বসালেই ৫,০০০ কয়েন ফ্রি (মজার টোকেন, টাকা নয়)\n\n👇 Start চাপলেই সরাসরি ঢুকবে — লগইন লাগবে না!"})
            api("setMyShortDescription", {"short_description": "✨ Mahadi Ai — AI চ্যাট, Nano Banana ছবি, ভিডিও, ভয়েস, গল্প 🤖 Start চাপলেই ঢুকো!"})
        except Exception as e: log.warning("setMyDescription %s", e)
        u=miniapp_url()
        if u:
            api("setChatMenuButton",{"menu_button":json.dumps({"type":"web_app","text":"🚀 Open App","web_app":{"url":u}})})
            log.info("chat menu button -> miniapp %s",u)
    except Exception as e: log.warning("setMyCommands %s", e)

def handle_update(upd):
    """One Telegram update (webhook server + tests)."""
    if "message" in upd: handle(upd["message"])
    elif "callback_query" in upd: handle_callback(upd["callback_query"])

def main():
    offset = 0
    if os.path.exists(STATE):
        try: offset = json.load(open(STATE)).get("offset", 0)
        except Exception: pass
    setup_bot_profile()
    log.info("Mahadi Ai agent polling offset=%s", offset)
    while True:
        try:
            resp = api("getUpdates", {"offset": offset, "timeout": 25}, timeout=40)
            for upd in resp.get("result", []):
                offset = upd["update_id"] + 1
                json.dump({"offset": offset}, open(STATE, "w"))
                if "message" in upd:
                    threading.Thread(target=handle, args=(upd["message"],), daemon=True).start()
                elif "callback_query" in upd:
                    threading.Thread(target=handle_callback, args=(upd["callback_query"],), daemon=True).start()
        except Exception as e:
            log.warning("poll error: %s", e); time.sleep(10)

if __name__ == "__main__":
    main()
