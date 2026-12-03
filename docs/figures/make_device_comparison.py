#!/usr/bin/env python3
"""Regenerate the per-device comparison figure for docs/1-Einstein-Formalisation.md.

Reads two logs of the Vulkan tensor pass, one per device, and plots each check's
residual on the first against the same check on the second on log-log axes.  The
diagonal is equality and the band is a factor of two.

Usage:
    python3 make_device_comparison.py HARDWARE_LOG SOFTWARE_LOG

With no arguments it reads /tmp/vk.txt and /tmp/vk-lvp.txt.
"""

import math
import re
import sys

CHECK_RE = re.compile(r"=\s*([0-9.eE+\-]+)\s+\(tol\s+([0-9.eE+\-]+)\)")


def values(path):
    out = []
    for line in open(path):
        m = CHECK_RE.search(line)
        if m:
            out.append(float(m.group(1)))
    return out


def main():
    hard, soft = (sys.argv[1], sys.argv[2]) if len(sys.argv) > 2 else (
        "/tmp/vk.txt", "/tmp/vk-lvp.txt")
    a, b = values(hard), values(soft)
    n = min(len(a), len(b))
    pairs = [(a[i], b[i]) for i in range(n) if a[i] > 0 and b[i] > 0]
    if not pairs:
        sys.exit("no residuals parsed")

    lo = 10 ** math.floor(math.log10(min(min(p) for p in pairs)) - 0.4)
    hi = 10 ** math.ceil(math.log10(max(max(p) for p in pairs)) + 0.4)
    W, H = 620, 540
    L, R, T, B = 74, 30, 34, 60

    def X(v):
        return L + (math.log10(v) - math.log10(lo)) / (math.log10(hi) - math.log10(lo)) * (W - L - R)

    def Y(v):
        return H - B - (math.log10(v) - math.log10(lo)) / (math.log10(hi) - math.log10(lo)) * (H - T - B)

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
           f'viewBox="0 0 {W} {H}"><rect width="100%" height="100%" fill="#ffffff"/>',
           f'<g font-family="Georgia, \'Times New Roman\', serif" font-size="13" fill="#222">']

    e = math.floor(math.log10(lo))
    while 10 ** e <= hi:
        v = 10 ** e
        out.append(f'<line x1="{X(v):.2f}" y1="{T}" x2="{X(v):.2f}" y2="{H - B}" stroke="#eee"/>')
        out.append(f'<line x1="{L}" y1="{Y(v):.2f}" x2="{W - R}" y2="{Y(v):.2f}" stroke="#eee"/>')
        out.append(f'<text x="{X(v):.2f}" y="{H - B + 18}" text-anchor="middle" font-size="11">1e{e}</text>')
        out.append(f'<text x="{L - 8}" y="{Y(v) + 4:.2f}" text-anchor="end" font-size="11">1e{e}</text>')
        e += 1

    # factor-two band
    band = []
    for i in range(80):
        v = lo * (hi / lo) ** (i / 79)
        band.append(f"{X(v):.2f},{Y(v / 2):.2f}")
    for i in reversed(range(80)):
        v = lo * (hi / lo) ** (i / 79)
        band.append(f"{X(v):.2f},{Y(v * 2):.2f}")
    out.append(f'<polygon points="{" ".join(band)}" fill="#c55a11" opacity="0.10"/>')
    out.append(f'<line x1="{X(lo):.2f}" y1="{Y(lo):.2f}" x2="{X(hi):.2f}" y2="{Y(hi):.2f}" '
               f'stroke="#555" stroke-width="1.1" stroke-dasharray="5,4"/>')

    for h, s in pairs:
        out.append(f'<circle cx="{X(h):.2f}" cy="{Y(s):.2f}" r="3.4" fill="#1f4e79" opacity="0.85"/>')

    out.append(f'<line x1="{L}" y1="{H - B}" x2="{W - R}" y2="{H - B}" stroke="#333" stroke-width="1.2"/>')
    out.append(f'<line x1="{L}" y1="{T}" x2="{L}" y2="{H - B}" stroke="#333" stroke-width="1.2"/>')
    out.append(f'<text x="{(L + W - R) / 2:.0f}" y="{H - 20}" text-anchor="middle" font-size="14">'
               f'residual on the RX 570</text>')
    out.append(f'<text x="22" y="{(T + H - B) / 2:.0f}" text-anchor="middle" font-size="14" '
               f'transform="rotate(-90 22 {(T + H - B) / 2:.0f})">residual on lavapipe</text>')
    out.append(f'<text x="{L + 12}" y="{T + 20}" font-size="12" fill="#555">'
               f'uniform scale 1e{math.floor(math.log10(lo))}; {len(pairs)} checks</text>')
    out.append("</g></svg>")
    open("device-comparison.svg", "w").write("\n".join(out) + "\n")
    print(f"wrote device-comparison.svg ({len(pairs)} checks)")


if __name__ == "__main__":
    main()
