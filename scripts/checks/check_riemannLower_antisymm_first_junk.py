"""Numerical check that first-pair antisymmetry needs differentiability of the Christoffel symbols.

In Lean the chart partial derivative is `fderiv`, whose value at a point where the field is
not differentiable is the junk value `0`.  If the metric is symmetric as a function but the
chart Christoffel symbols are not differentiable at the base point, then the two derivative
terms of `riemann` vanish there and only the quadratic part survives.  This script computes
the quadratic part alone, for random symmetric metrics and random first derivatives, and
reports

    max |R_abcd + R_bacd| / max |R| .

Unlike the metric case, a nonzero value here is a counterexample to the statement published
with differentiability hypotheses missing: build a `C^1` metric whose first derivatives are
continuous but not differentiable at the point (for instance by `|t|` in one coordinate) and
the Lean expressions at that point are exactly the ones computed here.  Run with
`python3 scripts/checks/check_riemannLower_antisymm_first_junk.py`.
"""
import numpy as np

N = 4
rng = np.random.default_rng(7)


def quadratic_riemann(g, dg):
    """Lowered Riemann tensor with the derivative terms set to zero."""
    gi = np.linalg.inv(g)
    G = np.zeros((N, N, N))  # G[a, b, c] = Gamma^a_{bc}
    for a in range(N):
        for b in range(N):
            for c in range(N):
                G[a, b, c] = 0.5 * sum(
                    gi[a, d] * (dg[b, d, c] + dg[c, b, d] - dg[d, b, c]) for d in range(N))
    R = np.zeros((N, N, N, N))  # R[a, b, c, d] = R^a_{bcd}
    for a in range(N):
        for b in range(N):
            for c in range(N):
                for d in range(N):
                    R[a, b, c, d] = (
                        sum(G[a, c, e] * G[e, d, b] for e in range(N))
                        - sum(G[a, d, e] * G[e, c, b] for e in range(N)))
    return np.einsum('ae,ebcd->abcd', g, R)


worst, scale_at_worst = 0.0, 0.0
for _ in range(200):
    g = rng.normal(size=(N, N))
    g = (g + g.T) / 2
    if abs(np.linalg.det(g)) < 0.5:
        continue
    dg = rng.normal(size=(N, N, N))
    R = quadratic_riemann(g, dg)
    dev = max(abs(R[a, b, c, d] + R[b, a, c, d])
              for a in range(N) for b in range(N) for c in range(N) for d in range(N))
    scale = max(abs(R).max(), 1e-12)
    if dev / scale > worst:
        worst, scale_at_worst = dev / scale, scale

print("max relative violation of R_abcd + R_bacd = 0 by the quadratic part alone:", worst)
print("scale at that trial:", scale_at_worst)
