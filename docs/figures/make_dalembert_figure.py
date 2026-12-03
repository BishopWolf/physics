#!/usr/bin/env python3
"""Regenerate the d'Alembert figure for docs/2-Cauchy-Problem.md.

The one-dimensional wave equation with initial displacement

    f(x) = exp(-x^2 / 0.08)

and zero initial velocity has the exact solution

    u(t, x) = (f(x + t) + f(x - t)) / 2,

which is the formula proved in Section 4 of the account.  The curves are that
formula evaluated, not a numerical integration: the figure illustrates the
two-way splitting of the pulse and the region of influence.

No dependencies beyond the standard library: it writes an SVG directly.
"""

xmin, xmax = -2.0, 2.0
umin, umax = -0.05, 0.55
W, H = 720, 430
L, R, T, B = 78, 150, 30, 56

TIMES = [(0.0, "#1f4e79"), (0.35, "#c55a11"),
         (0.7, "#548235"), (1.05, "#7030a0")]
WIDTH = 0.08


def X(x):
    return L + (x - xmin) / (xmax - xmin) * (W - L - R)


def Y(u):
    return T + (umax - u) / (umax - umin) * (H - T - B)


def f(x):
    # Half amplitude, so the initial pulse and the two halves it splits into
    # all fit inside the frame.
    return 0.5 * 2.718281828459045 ** (-x * x / WIDTH)


def u(t, x):
    return 0.5 * (f(x + t) + f(x - t))


def path(t, n=420):
    pts = []
    for i in range(n + 1):
        x = xmin + (xmax - xmin) * i / n
        pts.append(f"{X(x):.2f},{Y(u(t, x)):.2f}")
    return " ".join(pts)


out = []
out.append(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
           f'viewBox="0 0 {W} {H}">')
out.append('<rect width="100%" height="100%" fill="#ffffff"/>')
out.append('<g font-family="Georgia, \'Times New Roman\', serif" font-size="13" fill="#222">')

for v in (0.0, 0.1, 0.2, 0.3, 0.4, 0.5):
    y = Y(v)
    out.append(f'<line x1="{L}" y1="{y:.2f}" x2="{W - R}" y2="{y:.2f}" '
               f'stroke="#e6e6e6" stroke-width="1"/>')
    out.append(f'<text x="{L - 10}" y="{y + 4:.2f}" text-anchor="end">{v:.1f}</text>')
for x in (-2, -1, 0, 1, 2):
    xp = X(x)
    out.append(f'<line x1="{xp:.2f}" y1="{T}" x2="{xp:.2f}" y2="{H - B}" '
               f'stroke="#f0f0f0" stroke-width="1"/>')
    out.append(f'<text x="{xp:.2f}" y="{H - B + 20}" text-anchor="middle">{x}</text>')

for t, col in TIMES:
    out.append(f'<polyline points="{path(t)}" fill="none" stroke="{col}" '
               f'stroke-width="2.1"/>')

out.append(f'<line x1="{L}" y1="{H - B}" x2="{W - R}" y2="{H - B}" stroke="#333" stroke-width="1.2"/>')
out.append(f'<line x1="{L}" y1="{T}" x2="{L}" y2="{H - B}" stroke="#333" stroke-width="1.2"/>')
out.append(f'<text x="{(L + W - R) / 2:.0f}" y="{H - 16}" text-anchor="middle" '
           f'font-size="14">x</text>')
out.append(f'<text x="20" y="{(T + H - B) / 2:.0f}" text-anchor="middle" font-size="14" '
           f'transform="rotate(-90 20 {(T + H - B) / 2:.0f})">u(t, x)</text>')

out.append(f'<rect x="{L + 12}" y="{T + 8}" width="196" height="46" fill="#ffffff" '
           f'fill-opacity="0.92" stroke="#bbb" stroke-width="0.8" rx="3"/>')
out.append(f'<text x="{L + 24}" y="{T + 28}" font-size="12" fill="#555">'
           f'f(x) = ½ exp(−x² / 0.08),  g(x) = 0</text>')
out.append(f'<text x="{L + 24}" y="{T + 46}" font-size="12" fill="#555">'
           f'two pulses, half amplitude each</text>')

x0 = W - R + 20
out.append(f'<text x="{x0}" y="{T + 16}" font-size="12" fill="#555">t</text>')
for k, (t, col) in enumerate(TIMES):
    y = T + 40 + 26 * k
    out.append(f'<line x1="{x0}" y1="{y}" x2="{x0 + 22}" y2="{y}" stroke="{col}" stroke-width="2.5"/>')
    out.append(f'<text x="{x0 + 30}" y="{y + 4}">= {t:g}</text>')

out.append("</g></svg>")
open("dalembert.svg", "w").write("\n".join(out) + "\n")
print("wrote dalembert.svg")
