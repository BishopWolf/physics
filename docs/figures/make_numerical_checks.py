#!/usr/bin/env python3
"""Regenerate the numerical-residual figure for the article.

Runs the Vulkan tensor pass (or reads a saved log) and plots, on a common
logarithmic scale, every residual it reports: curvature closed forms,
Kretschmann scalars, frame components and the ADM checks on the flat FLRW
slices.  The tolerance used by the host is drawn per row, so a reader sees how
far each check sits from its threshold.

Writes an SVG directly; no dependencies beyond the standard library.

Usage:
    python3 make_numerical_checks.py [logfile]

With no logfile the script runs ../../gravitation/vulkan/gr_vulkan.
"""

import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(HERE, "..", "..", "gravitation", "vulkan", "gr_vulkan")
SHADER = os.path.join(HERE, "..", "..", "gravitation", "vulkan",
                      "shaders", "tensor.comp.spv")

CASE_RE = re.compile(r"^case (\d+)\s+(.*)$")
CHECK_RE = re.compile(r"=\s*([0-9.eE+\-]+)\s+\(tol\s+([0-9.eE+\-]+)\)")

SHORT = [
    ("frame Ricci", "frame Ric"),
    ("Kretschmann", "Kretschmann"),
    ("Weyl", "Weyl E"),
    ("R^t_rtr", "R^t_rtr"),
    ("R^t_theta", "R^t_thetatheta"),
    ("R^r_theta", "R^r_thetar"),
    ("R^theta_phi", "R^theta_phitheta"),
    ("vacuum", "vacuum"),
    ("G - 8 pi T_Maxwell", "Einstein-Maxwell"),
    ("ADM flow", "Kasner flow"),
    ("time symmetric", "planar 3R=0"),
    ("ADM", "K, trK, H_ADM"),
    ("FLRW closed form", "FLRW closed form"),
    ("G - 8 pi diag", "interior G-8piT"),
    ("Ric - Lambda g", "Ric-Lambda g"),
    ("max|Ric|", "Ric"),
    ("max|R|", "R"),
    ("max|G|", "G"),
]


def short_label(text):
    for key, name in SHORT:
        if key in text:
            return name
    return text.split("=")[0].strip()[2:22] or "check"


def read_log():
    if len(sys.argv) > 1:
        with open(sys.argv[1]) as fh:
            return fh.read()
    env = dict(os.environ)
    icd = "/usr/share/vulkan/icd.d/lvp_icd.json"
    if "VK_ICD_FILENAMES" not in env and os.path.exists(icd):
        env["VK_ICD_FILENAMES"] = icd
    out = subprocess.run([BINARY, SHADER], cwd=os.path.dirname(BINARY),
                         env=env, capture_output=True, text=True)
    return out.stdout


def parse(text):
    rows, case = [], ""
    for line in text.splitlines():
        m = CASE_RE.match(line.strip())
        if m:
            case = f"{m.group(1)}: {m.group(2).strip()[:30]}"
            continue
        m = CHECK_RE.search(line)
        if m:
            rows.append((case, short_label(line), float(m.group(1)),
                         float(m.group(2))))
    return rows


def main():
    rows = parse(read_log())
    if not rows:
        sys.exit("no residuals parsed")

    import math

    vals = [r[2] for r in rows if r[2] > 0]
    lo = 10 ** math.floor(math.log10(min(vals)) - 0.3)
    hi = 10 ** math.ceil(math.log10(max([r[2] for r in rows] + [1e-5])) + 0.2)

    rowh, top, left, right, bottom = 17, 58, 300, 86, 44
    W = 860
    H = top + rowh * len(rows) + bottom

    def X(v):
        return left + (math.log10(v) - math.log10(lo)) / (
            math.log10(hi) - math.log10(lo)) * (W - left - right)

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" '
           f'height="{H}" viewBox="0 0 {W} {H}" font-family="serif">',
           f'<rect width="{W}" height="{H}" fill="white"/>',
           f'<text x="{left}" y="22" font-size="15">Numerical residuals of '
           'the Vulkan tensor pass</text>',
           f'<text x="{left}" y="38" font-size="12" fill="#444">bar length '
           'is the reported maximum deviation;</text>',
           f'<text x="{left}" y="52" font-size="12" fill="#444">the dashed '
           'tick marks the tolerance used for that check</text>']

    # Decade gridlines.
    e = math.floor(math.log10(lo))
    while 10 ** e <= hi:
        x = X(10 ** e)
        out.append(f'<line x1="{x:.2f}" y1="{top - 6}" x2="{x:.2f}" '
                   f'y2="{top + rowh * len(rows)}" stroke="#e6e6e6"/>')
        out.append(f'<text x="{x:.2f}" y="{top + rowh * len(rows) + 16}" '
                   f'font-size="11" text-anchor="middle">'
                   f'1e{e}</text>')
        e += 1

    for i, (case, label, val, tol) in enumerate(rows):
        y = top + i * rowh
        ok = val <= tol
        colour = "#2e7d32" if ok else "#c62828"
        out.append(f'<text x="{left - 8}" y="{y + 11}" font-size="11" '
                   f'text-anchor="end">{case} · {label}</text>')
        x0 = X(lo)
        xv = max(X(max(val, lo * 1.01)), x0 + 0.6)
        out.append(f'<rect x="{x0:.2f}" y="{y + 2}" width="{xv - x0:.2f}" '
                   f'height="{rowh - 7}" fill="{colour}" opacity="0.75"/>')
        xt = X(tol)
        out.append(f'<line x1="{xt:.2f}" y1="{y}" x2="{xt:.2f}" '
                   f'y2="{y + rowh - 3}" stroke="#111" stroke-width="1.2" '
                   f'stroke-dasharray="2,2"/>')
        out.append(f'<text x="{W - right + 10}" y="{y + 11}" font-size="10" '
                   f'fill="#333">{val:.1e}</text>')

    out.append('</svg>')
    path = os.path.join(HERE, "numerical-checks.svg")
    with open(path, "w") as fh:
        fh.write("\n".join(out) + "\n")
    print(f"wrote {path} ({len(rows)} checks)")


if __name__ == "__main__":
    main()
