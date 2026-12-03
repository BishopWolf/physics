#!/usr/bin/env python3
"""Regenerate the layer-status figure for docs/3-CBG-Theorem.md.

Each of the six layers C1-C6 of the Choquet-Bruhat-Geroch theorem is drawn with
the scope it reaches in this development, taken from the layer table of Section
3.  Amber marks a layer proved only on the models named; red marks a layer that
exists here only as an interface.  No layer is met at manifold scope.

No dependencies beyond the standard library: it writes an SVG directly.
"""

W, H = 780, 500
L, T = 40, 74
ROW = 58
PILL_X = 330
PILL_W = 380
AMBER = "#c55a11"
AMBER_FILL = "#fbe6d8"
RED = "#9c2a2a"
RED_FILL = "#f7dede"

LAYERS = [
    ("C1", "Manifold Lorentzian geometry", "coordinate and global-coordinate charts", AMBER),
    ("C2", "Analysis on the slice", "box and curved-slice Sobolev theory", AMBER),
    ("C3", "Reduced local existence", "linearised box and isotropic FLRW", AMBER),
    ("C4", "Gauge recovery and propagation", "linearised box and isotropic FLRW", AMBER),
    ("C5", "Patching and maximality", "abstract systems, one open interval", AMBER),
    ("C6", "Statement and composition", "interface only", RED),
]

out = []
out.append(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
           f'viewBox="0 0 {W} {H}">')
out.append('<rect width="100%" height="100%" fill="#ffffff"/>')
out.append('<g font-family="Georgia, \'Times New Roman\', serif" font-size="13" fill="#222">')

out.append(f'<text x="{L}" y="{T - 34}" font-size="12" fill="#555">layer</text>')
out.append(f'<text x="{PILL_X}" y="{T - 34}" font-size="12" fill="#555">'
           f'scope reached in this development</text>')

for i, (cid, name, scope, colour) in enumerate(LAYERS):
    y = T + i * ROW
    out.append(f'<text x="{L}" y="{y + 22}" font-size="15">{cid}</text>')
    out.append(f'<text x="{L + 34}" y="{y + 22}">{name}</text>')
    fill = AMBER_FILL if colour == AMBER else RED_FILL
    out.append(f'<rect x="{PILL_X}" y="{y + 2}" width="{PILL_W}" height="30" rx="15" '
               f'fill="{fill}" stroke="{colour}" stroke-width="1.1"/>')
    out.append(f'<text x="{PILL_X + 16}" y="{y + 22}" font-size="12.5" fill="#333">{scope}</text>')

base = T + len(LAYERS) * ROW + 12
out.append(f'<rect x="{L}" y="{base - 9}" width="34" height="18" rx="9" '
           f'fill="{AMBER_FILL}" stroke="{AMBER}" stroke-width="1.1"/>')
out.append(f'<text x="{L + 44}" y="{base + 5}" font-size="12.5">'
           f'proved only on the models named</text>')
out.append(f'<rect x="{L + 330}" y="{base - 9}" width="34" height="18" rx="9" '
           f'fill="{RED_FILL}" stroke="{RED}" stroke-width="1.1"/>')
out.append(f'<text x="{L + 374}" y="{base + 5}" font-size="12.5">interface only</text>')
out.append(f'<text x="{L}" y="{base + 34}" font-size="12.5" fill="#555">'
           f'No layer is met at manifold scope: each is one more scale of the theorem, not the theorem.</text>')

out.append("</g></svg>")
open("layers.svg", "w").write("\n".join(out) + "\n")
print("wrote layers.svg")
