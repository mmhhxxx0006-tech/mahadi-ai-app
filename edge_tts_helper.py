#!/usr/bin/env python3
"""Edge neural TTS helper for Mahadi Ai bot (run with .venv-motion-tools python).

Usage: edge_tts_helper.py VOICE RATE_PERCENT PITCH_HZ < text.txt > out.mp3
Free Microsoft Edge neural voices — the closest free option to ElevenLabs
quality, but NOT ElevenLabs and not an exact copy of any ElevenLabs voice.
"""
import asyncio, os, ssl, sys

import edge_tts
import edge_tts.communicate as _comm

# The egress proxy re-signs TLS; edge-tts defaults to certifi, which rejects
# it. Use the system/proxy CA bundle instead when one is configured.
_ca = os.environ.get("SSL_CERT_FILE")
if _ca and os.path.exists(_ca):
    _comm.SSL_CTX = ssl.create_default_context(cafile=_ca)


async def main():
    voice, rate, pitch = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    text = sys.stdin.read().strip()
    if not text:
        return
    proxy = os.environ.get("https_proxy") or os.environ.get("HTTPS_PROXY")
    comm = edge_tts.Communicate(
        text, voice=voice, rate=f"{rate:+d}%", pitch=f"{pitch:+d}Hz", proxy=proxy)
    out = sys.stdout.buffer
    async for chunk in comm.stream():
        if chunk["type"] == "audio":
            out.write(chunk["data"])
    out.flush()


if __name__ == "__main__":
    asyncio.run(main())
