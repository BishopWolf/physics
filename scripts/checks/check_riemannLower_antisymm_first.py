"""Numerical check of the first-pair antisymmetry of the lowered Riemann tensor.

Builds a metric that is
  (a) symmetric only at the base point, with arbitrary first derivatives, and
  (b) symmetric as a function (symmetric first and second derivatives),
computes the Christoffel symbols, the chart Riemann tensor (by central differences of
the symbols) and the lowered Riemann tensor at the base point, and reports

    max |R_abcd + R_bacd|

for both cases.  Case (b) must be at round-off level: that is the sanity check on the
computation.  Case (a) is the counterexample to the published statement of
`WeakCosmicCensorship.riemannLower_antisymm_first`, whose only symmetry hypothesis is at
the point.  Run with `python3 scripts/checks/check_riemannLower_antisymm_first.py`.
"""
import numpy as np

N, H = 4, 1e-6
rng = np.random.default_rng(11)
A = rng.normal(size=(N, N)); A = (A + A.T) / 2; A += N * np.eye(N)


def run(B, C, label):
    def gmat(y):
        M = A.copy()
        for a in range(N):
            for b in range(N):
                M[a, b] += sum(B[a, b, c] * y[c] for c in range(N))
                M[a, b] += 0.5 * sum(C[a, b, c, d] * y[c] * y[d]
                                     for c in range(N) for d in range(N))
        return M

    def dg(a, b, c, y):
        return B[a, b, c] + sum(C[a, b, c, d] * y[d] for d in range(N))

    def christ(y):
        gi = np.linalg.inv(gmat(y)); G = np.zeros((N, N, N))
        for a in range(N):
            for b in range(N):
                for c in range(N):
                    G[a, b, c] = 0.5 * sum(gi[a, d] * (dg(d, c, b, y) + dg(b, d, c, y)
                                                        - dg(b, c, d, y)) for d in range(N))
        return G

    G0 = christ(np.zeros(N))

    def dG(a, b, c, k):
        y1 = np.zeros(N); y1[k] = H
        y2 = np.zeros(N); y2[k] = -H
        return (christ(y1)[a, b, c] - christ(y2)[a, b, c]) / (2 * H)

    R = np.zeros((N, N, N, N))
    for a in range(N):
        for b in range(N):
            for c in range(N):
                for d in range(N):
                    R[a, b, c, d] = (dG(a, d, b, c) - dG(a, c, b, d)
                                     + sum(G0[a, c, e] * G0[e, d, b] for e in range(N))
                                     - sum(G0[a, d, e] * G0[e, c, b] for e in range(N)))
    RL = np.einsum('ae,ebcd->abcd', A, R)
    err = np.max(np.abs(RL + np.einsum('abcd->bacd', RL)))
    print(f"{label:38s} max|R_abcd + R_bacd| = {err:.3e}   (max|R| = {np.max(np.abs(RL)):.3e})")


B = rng.normal(size=(N, N, N)); C = rng.normal(size=(N, N, N, N))
run(B, C, "g symmetric at the point only")
run(0.5 * (B + B.transpose(1, 0, 2)), 0.5 * (C + C.transpose(0, 1, 3, 2)), "g symmetric as a function")
