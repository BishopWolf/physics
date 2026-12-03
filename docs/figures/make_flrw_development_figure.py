#!/usr/bin/env python3
"""Regenerate the FLRW development figure for docs/2-Cauchy-Problem.md.

Three solutions of the reduced evolution equation

    2 a a'' + (a')^2 + k = Lambda a^2

with constraint-satisfying data, 3((a')^2 + k) = Lambda a^2 at t = 0, all
starting from a(0) = 1 and a'(0) = 1:

    k = 0,   Lambda = 0     a(t) = 1 + t                     (linear)
    k = 0,   Lambda = 3     a(t) = exp(t)                    (de Sitter)
    k = 0.3, Lambda = 3.9   a(t) = A cosh(mu (t - t0))       (curved)

with mu = sqrt(1.3), A = sqrt(0.3/1.3) and t0 = arccosh(1/A)/mu.  The curves are
the closed forms; the pass checks the extrinsic curvature and constraint
combinations of a curved slice of the same family (Section 6).

No dependencies beyond the standard library: it writes an SVG directly.
"""

import math

tmin, tmax = 0.0, 1.0
amin, amax = 0.95, 3.1
W, H = 720, 430
L, R, T, B = 78, 160, 30, 56

MU = math.sqrt(1.3)
AMP = math.sqrt(0.3 / 1.3)
T0 = -math.acosh(1.0 / AMP) / MU

CURVES = [
    (0.0, "#1f4e79", "k = 0,  Λ = 0", lambda t: 1.0 + t),
    (1.0, "#c55a11", "k = 0,  Λ = 3", lambda t: math.exp(t)),
    (2.0, "#548235", "k = 0.3, Λ = 3.9", lambda t: AMP * math.cosh(MU * (t - T0))),
]


def X(t):
    return L + (t - tmin) / (tmax - tmin) * (W - L - R)


def Y(a):
    return T + (amax - a) / (amax - amin) * (H - T - B)


def path(fn, n=300):
    pts = []
    for i in range(n + 1):
        t = tmin + (tmax - tmin) * i / n
        pts.append(f"{X(t):.2f},{Y(fn(t)):.2f}")
    return " ".join(pts)


out = []
out.append(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
           f'viewBox="0 0 {W} {H}">')
out.append('<rect width="100%" height="100%" fill="#ffffff"/>')
out.append('<g font-family="Georgia, \'Times New Roman\', serif" font-size="13" fill="#222">')

for a in (1.0, 1.5, 2.0, 2.5, 3.0):
    y = Y(a)
    out.append(f'<line x1="{L}" y1="{y:.2f}" x2="{W - R}" y2="{y:.2f}" '
               f'stroke="#e6e6e6" stroke-width="1"/>')
    out.append(f'<text x="{L - 10}" y="{y + 4:.2f}" text-anchor="end">{a:.1f}</text>')
for t in (0.0, 0.2, 0.4, 0.6, 0.8, 1.0):
    x = X(t)
    out.append(f'<line x1="{x:.2f}" y1="{T}" x2="{x:.2f}" y2="{H - B}" '
               f'stroke="#f0f0f0" stroke-width="1"/>')
    out.append(f'<text x="{x:.2f}" y="{H - B + 20}" text-anchor="middle">{t:.1f}</text>')

for _, col, _, fn in CURVES:
    out.append(f'<polyline points="{path(fn)}" fill="none" stroke="{col}" stroke-width="2.1"/>')

# common initial data
out.append(f'<circle cx="{X(0.0):.2f}" cy="{Y(1.0):.2f}" r="3.4" fill="#222"/>')

out.append(f'<line x1="{L}" y1="{H - B}" x2="{W - R}" y2="{H - B}" stroke="#333" stroke-width="1.2"/>')
out.append(f'<line x1="{L}" y1="{T}" x2="{L}" y2="{H - B}" stroke="#333" stroke-width="1.2"/>')
out.append(f'<text x="{(L + W - R) / 2:.0f}" y="{H - 16}" text-anchor="middle" '
           f'font-size="14">t</text>')
out.append(f'<text x="20" y="{(T + H - B) / 2:.0f}" text-anchor="middle" font-size="14" '
           f'transform="rotate(-90 20 {(T + H - B) / 2:.0f})">a(t)</text>')

x0 = W - R + 18
out.append(f'<text x="{x0}" y="{T + 16}" font-size="12" fill="#555">data at t = 0</text>')
out.append(f'<text x="{x0}" y="{T + 34}" font-size="12" fill="#555">a = 1, a′ = 1</text>')
for k, (_, col, label, _) in enumerate(CURVES):
    y = T + 66 + 30 * k
    out.append(f'<line x1="{x0}" y1="{y}" x2="{x0 + 22}" y2="{y}" stroke="{col}" stroke-width="2.5"/>')
    out.append(f'<text x="{x0 + 30}" y="{y + 4}" font-size="12.5">{label}</text>')
out.append(f'<text x="{x0}" y="{T + 66 + 30 * 3 + 10}" font-size="11.5" fill="#555">'
           f'3((a′)² + k) = Λa² at t = 0</text>')

out.append("</g></svg>")
open("flrw-development.svg", "w").write("\n".join(out) + "\n")
print("wrote flrw-development.svg")
