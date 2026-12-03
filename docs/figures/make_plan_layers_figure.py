#!/usr/bin/env python3
"""Regenerate the layer-status figure for docs/Constraint-Solving.md.

The layers L0-L5 of the plan, with the status each has today: L0 done as an
interface, L1 stated as an interface, and L2-L5 open.  The statuses are the ones
in the layer table of Section 5.

No dependencies beyond the standard library: it writes an SVG directly.
"""

W, H = 800, 492
L, T = 40, 74
ROW = 58
PILL_X = 300
PILL_W = 420
GREEN = "#2e6b3a"
GREEN_FILL = "#e2f0e5"
AMBER = "#c55a11"
AMBER_FILL = "#fbe6d8"
RED = "#9c2a2a"
RED_FILL = "#f7dede"

LAYERS = [
    ("L0", "Conformal decomposition", "done: factor, shift, σ, τ, both residuals", GREEN),
    ("L1", "Manifold Sobolev spaces", "interface stated, space not constructed", AMBER),
    ("L2", "Linearised operator", "open: Fredholm, maximum principle, estimates", RED),
    ("L3", "Nonlinear existence", "open: fixed point, small-data hypotheses", RED),
    ("L4", "Regularity and uniqueness", "open: comparison with the known instances", RED),
    ("L5", "Handing off to the hyperbolic layer", "open: depends on L1–L4", RED),
]

out = []
out.append(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
           f'viewBox="0 0 {W} {H}">')
out.append('<rect width="100%" height="100%" fill="#ffffff"/>')
out.append('<g font-family="Georgia, \'Times New Roman\', serif" font-size="13" fill="#222">')

out.append(f'<text x="{L}" y="{T - 34}" font-size="12" fill="#555">layer</text>')
out.append(f'<text x="{PILL_X}" y="{T - 34}" font-size="12" fill="#555">status today</text>')

for i, (lid, name, scope, colour) in enumerate(LAYERS):
    y = T + i * ROW
    out.append(f'<text x="{L}" y="{y + 22}" font-size="15">{lid}</text>')
    out.append(f'<text x="{L + 34}" y="{y + 22}">{name}</text>')
    fill = {GREEN: GREEN_FILL, AMBER: AMBER_FILL, RED: RED_FILL}[colour]
    out.append(f'<rect x="{PILL_X}" y="{y + 2}" width="{PILL_W}" height="30" rx="15" '
               f'fill="{fill}" stroke="{colour}" stroke-width="1.1"/>')
    out.append(f'<text x="{PILL_X + 16}" y="{y + 22}" font-size="12.5" fill="#333">{scope}</text>')

base = T + len(LAYERS) * ROW + 12
legend = [(GREEN, GREEN_FILL, "done as an interface", 0),
          (AMBER, AMBER_FILL, "interface stated", 240),
          (RED, RED_FILL, "open", 420)]
for colour, fill, label, dx in legend:
    out.append(f'<rect x="{L + dx}" y="{base - 9}" width="34" height="18" rx="9" '
               f'fill="{fill}" stroke="{colour}" stroke-width="1.1"/>')
    out.append(f'<text x="{L + dx + 44}" y="{base + 5}" font-size="12.5">{label}</text>')
out.append(f'<text x="{L}" y="{base + 34}" font-size="12.5" fill="#555">'
           f'No layer solves a boundary-value problem: the elliptic existence theorem is T9 of the task list.</text>')

out.append("</g></svg>")
open("plan-layers.svg", "w").write("\n".join(out) + "\n")
print("wrote plan-layers.svg")
