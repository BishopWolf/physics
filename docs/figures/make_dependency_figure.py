#!/usr/bin/env python3
"""Regenerate the layer-dependency figure for docs/3-CBG-Theorem.md.

The order forced by the dependencies of Section 5: C1 and C2 can be built in
parallel, C3 needs both, and C4, C5 and C6 follow in that order.  The nearest
target, C3 restricted to smooth data in a fixed gauge, is marked.

No dependencies beyond the standard library: it writes an SVG directly.
"""

W, H = 800, 300
TOP = 34
BOX_W, BOX_H = 170, 58
BLUE = "#1f4e79"
BLUE_FILL = "#e8eef6"
AMBER = "#c55a11"
AMBER_FILL = "#fbe6d8"
RED = "#9c2a2a"
RED_FILL = "#f7dede"
GREY = "#555555"


def box(x, y, title, sub, colour, fill):
    out = []
    out.append(f'<rect x="{x}" y="{y}" width="{BOX_W}" height="{BOX_H}" rx="7" '
               f'fill="{fill}" stroke="{colour}" stroke-width="1.3"/>')
    out.append(f'<text x="{x + BOX_W / 2:.0f}" y="{y + 24}" text-anchor="middle" '
               f'font-size="13" fill="#222">{title}</text>')
    out.append(f'<text x="{x + BOX_W / 2:.0f}" y="{y + 43}" text-anchor="middle" '
               f'font-size="11.5" fill="#555">{sub}</text>')
    return out


def arrow(x1, y1, x2, y2):
    return [f'<line x1="{x1:.0f}" y1="{y1:.0f}" x2="{x2:.0f}" y2="{y2:.0f}" '
            f'stroke="{GREY}" stroke-width="1.4" marker-end="url(#head)"/>']


out = []
out.append(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
           f'viewBox="0 0 {W} {H}">')
out.append('<defs><marker id="head" markerWidth="9" markerHeight="9" refX="7" refY="3" '
           'orient="auto"><path d="M0,0 L0,6 L7,3 z" fill="#555"/></marker></defs>')
out.append('<rect width="100%" height="100%" fill="#ffffff"/>')
out.append('<g font-family="Georgia, \'Times New Roman\', serif" font-size="13" fill="#222">')

out += box(30, TOP, "C1  Manifold geometry", "coordinate scope", BLUE, BLUE_FILL)
out += box(30, TOP + 88, "C2  Slice analysis", "box Sobolev scope", BLUE, BLUE_FILL)
out += box(224, TOP + 44, "C3  Local existence", "linearised box, FLRW", AMBER, AMBER_FILL)
out += box(418, TOP + 44, "C4  Gauge recovery", "linearised box, FLRW", AMBER, AMBER_FILL)
out += box(612, TOP + 44, "C5  Maximality", "abstract, one interval", AMBER, AMBER_FILL)
out += box(612, TOP + 152, "C6  Composition", "interface only", RED, RED_FILL)

out += arrow(30 + BOX_W, TOP + 22, 220, TOP + 64)
out += arrow(30 + BOX_W, TOP + 110, 220, TOP + 84)
out += arrow(224 + BOX_W, TOP + 73, 414, TOP + 73)
out += arrow(418 + BOX_W, TOP + 73, 608, TOP + 73)
out += arrow(612 + BOX_W / 2, TOP + 102, 612 + BOX_W / 2, TOP + 148)

out.append(f'<rect x="{224 - 8}" y="{TOP + 44 - 8}" width="{BOX_W + 16}" '
           f'height="{BOX_H + 16}" rx="10" fill="none" stroke="{AMBER}" '
           f'stroke-width="1.9" stroke-dasharray="7,4"/>')
out.append(f'<text x="224" y="{TOP + 130}" font-size="11.5" fill="{AMBER}">'
           f'nearest target: smooth</text>')
out.append(f'<text x="224" y="{TOP + 145}" font-size="11.5" fill="{AMBER}">'
           f'data in a fixed gauge</text>')

out.append(f'<text x="30" y="{H - 20}" font-size="12" fill="#555">'
           f'C1 and C2 are independent and can be built in parallel; every other arrow is forced.</text>')

out.append("</g></svg>")
open("layer-dependencies.svg", "w").write("\n".join(out) + "\n")
print("wrote layer-dependencies.svg")
