"""Numerical check of the hypothesis strength of `WeakCosmicCensorship.gauss_curvature_lowered`.

The published statement takes `ContDiffAt ℝ 2 ι x`.  Its right-hand side is
`Σ_e h_ae R³^e{}_{bcd} + K_ac K_bd − K_ad K_bc`, and `riemann3` is built from
`pd3` of the chart Christoffel symbols of the induced metric.  Those symbols are
differentiable at `x` only when the *second* derivatives of `ι` are differentiable
at `x`, which `ContDiffAt 2` does not supply: `h = Jᵀ g J` is then `C¹`, so
`∂h` is continuous and can have a kink.

In Lean `pd3` is `fderiv`, whose value at a point where the function is not
differentiable is the junk value `0`.  This script takes the flat ambient metric
and the graph-like slice

    ι(y) = (f(y), y_1, y_2, y_3),   f(y) = ε y_1 + ½|y|² + δ y_1²|y_1|,

which is `C²` but not `C³` at the origin (`f_{111} = 6δ sign(y_1)`), while its
two-jet at the origin is that of the smooth `f₀ = ε y_1 + ½|y|²`.  Because
`f_1(0) = ε ≠ 0`, the symbol table of the induced metric is *not* differentiable
at the origin, so both `pd3` terms of `riemann3` are junk zero there, whereas the
true value of their combination is not zero.  At the origin the script reports

  * `max |LHS|`, the ambient Riemann tensor pulled back along the frame (zero,
    the ambient metric being constant);
  * `max |RHS_true|`, the right-hand side built from the *true* derivative of the
    slice symbols (zero, which is Gauss's equation and a check of the formulas);
  * `max |RHS_junk|`, the same with the two `pd3` terms set to zero, i.e. the
    value the published statement attributes to the right-hand side;
  * `max |slice derivative part|`, the size of the term that is dropped;
  * the one-sided derivatives of `∂_1 h_11` at the origin, which differ, showing
    that the symbol table really is non-differentiable there.

It also compares the four halves of the two decompositions.  On this example the
ambient `∂Γ` and `ΓΓ` halves both vanish, while the slice `∂Γ³` and `Γ³Γ³`
halves are nonzero and of opposite signs: neither half of the split proposed for
the proof (identify the `∂Γ` parts, then the `ΓΓ` parts) is an identity.

Run with `python3 scripts/checks/check_gauss_lowered_c3.py`.
"""
import numpy as np

EPS = 0.5    # slope of the graph at the origin
DELTA = 0.5  # size of the C²-not-C³ perturbation

N4, N3 = 4, 3
g = np.diag([-1.0, 1.0, 1.0, 1.0])


def f(y):
    return EPS * y[0] + 0.5 * float(y @ y) + DELTA * y[0] ** 2 * abs(y[0])


def fa(y, a):
    if a == 0:
        return EPS + y[0] + 3.0 * DELTA * y[0] * abs(y[0])
    return y[a]


def fab(y, a, b):
    if a == 0 and b == 0:
        return 1.0 + 6.0 * DELTA * abs(y[0])
    if a == b:
        return 1.0
    return 0.0


def fabc(y, a, b, c):
    """Third derivative where it exists; the value at the origin is the limit 0."""
    if a == 0 and b == 0 and c == 0:
        return 6.0 * DELTA * np.sign(y[0])
    return 0.0


def jet(y):
    """`J`, `∂J`, `∂∂J` of the immersion at `y`, as (4,3), (3,4,3), (3,3,4,3)."""
    J = np.zeros((N4, N3))
    dJ = np.zeros((N3, N4, N3))
    ddJ = np.zeros((N3, N3, N4, N3))
    for a in range(N3):
        J[0, a] = fa(y, a)
        J[a + 1, a] = 1.0
    for b in range(N3):
        for a in range(N3):
            dJ[b, 0, a] = fab(y, a, b)
    for c in range(N3):
        for b in range(N3):
            for a in range(N3):
                ddJ[c, b, 0, a] = fabc(y, a, b, c)
    return J, dJ, ddJ


def induce(J, dJ, ddJ):
    h = J.T @ g @ J
    dh = np.array([dJ[c].T @ g @ J + J.T @ g @ dJ[c] for c in range(N3)])
    ddh = np.zeros((N3, N3, N3, N3))  # ddh[c, b] = ∂_c ∂_b h
    for c in range(N3):
        for b in range(N3):
            ddh[c, b] = (ddJ[c, b].T @ g @ J + dJ[b].T @ g @ dJ[c]
                         + dJ[c].T @ g @ dJ[b] + J.T @ g @ ddJ[c, b])
    return h, dh, ddh


def christoffel3(h, dh):
    hi = np.linalg.inv(h)
    G = np.zeros((N3, N3, N3))  # G[a, d, b] = Γ³^a_{db}
    for a in range(N3):
        for d in range(N3):
            for b in range(N3):
                G[a, d, b] = 0.5 * sum(
                    hi[a, e] * (dh[d, e, b] + dh[b, d, e] - dh[e, d, b])
                    for e in range(N3))
    return G


def dchristoffel3(h, dh, ddh):
    hi = np.linalg.inv(h)
    dG = np.zeros((N3, N3, N3, N3))  # dG[c, a, d, b] = ∂_c Γ³^a_{db}
    for c in range(N3):
        dhi = -hi @ dh[c] @ hi
        for a in range(N3):
            for d in range(N3):
                for b in range(N3):
                    dG[c, a, d, b] = 0.5 * sum(
                        dhi[a, e] * (dh[d, e, b] + dh[b, d, e] - dh[e, d, b])
                        + hi[a, e] * (ddh[c, d, e, b] + ddh[c, b, d, e]
                                      - ddh[c, e, d, b])
                        for e in range(N3))
    return dG


def riemann3(G, dG):
    R = np.zeros((N3, N3, N3, N3))  # R[a, b, c, d]
    for a in range(N3):
        for b in range(N3):
            for c in range(N3):
                for d in range(N3):
                    R[a, b, c, d] = (
                        dG[c, a, d, b] - dG[d, a, c, b]
                        + sum(G[a, c, e] * G[e, d, b] for e in range(N3))
                        - sum(G[a, d, e] * G[e, c, b] for e in range(N3)))
    return R


def quad_riemann3(G):
    """The `ΓΓ` part of `riemann3` alone, i.e. Lean's value with both `pd3` terms junk 0."""
    Q = np.zeros((N3, N3, N3, N3))
    for a in range(N3):
        for b in range(N3):
            for c in range(N3):
                for d in range(N3):
                    Q[a, b, c, d] = (sum(G[a, c, e] * G[e, d, b] for e in range(N3))
                                     - sum(G[a, d, e] * G[e, c, b] for e in range(N3)))
    return Q


def unit_normal(J, y):
    grad = np.array([fa(y, a) for a in range(N3)])
    n0 = 1.0 / np.sqrt(1.0 - float(grad @ grad))
    n = np.zeros(N4)
    n[0] = n0
    n[1:] = n0 * grad
    return n


def second_fund_form(J, dJ, n):
    K = np.zeros((N3, N3))
    for a in range(N3):
        for b in range(N3):
            K[a, b] = -sum(g[A, B] * dJ[a, B, b] * n[A]
                           for A in range(N4) for B in range(2))
    return K


y = np.zeros(3)
J, dJ, ddJ = jet(y)
h, dh, ddh = induce(J, dJ, ddJ)
G = christoffel3(h, dh)
dG = dchristoffel3(h, dh, ddh)
R = riemann3(G, dG)
Q = quad_riemann3(G)
n = unit_normal(J, y)
K = second_fund_form(J, dJ, n)

# The ambient metric is constant: its Christoffel symbols, their derivatives and
# the Riemann tensor all vanish, so both ambient halves are zero.
ambient_deriv_half = np.zeros((N3, N3, N3, N3))
ambient_quad_half = np.zeros((N3, N3, N3, N3))
lhs = np.zeros((N3, N3, N3, N3))

def contract(A):
    """`Σ_e h_ae A[e, b, c, d]`."""
    return np.einsum('ae,ebcd->abcd', h, A)

slice_deriv_half = contract(R - Q)
slice_quad_half = contract(Q)
kk = np.zeros((N3, N3, N3, N3))
for a in range(N3):
    for b in range(N3):
        for c in range(N3):
            for d in range(N3):
                kk[a, b, c, d] = K[a, c] * K[b, d] - K[a, d] * K[b, c]

rhs_true = slice_deriv_half + slice_quad_half + kk
rhs_junk = slice_quad_half + kk  # the published right-hand side at this point

print("max |LHS|                                :", np.abs(lhs).max())
print("max |RHS_true|                           :", np.abs(rhs_true).max())
print("max |RHS_junk|                           :", np.abs(rhs_junk).max())
print("max |slice derivative part|              :", np.abs(slice_deriv_half).max())
print("max |slice quadratic part|               :", np.abs(slice_quad_half).max())
print("max |ambient derivative half|            :", np.abs(ambient_deriv_half).max())
print("max |ambient quadratic half|             :", np.abs(ambient_quad_half).max())
print("max |K K|                                :", np.abs(kk).max())
print()
print("component (1,1,2,2): LHS =", lhs[0, 0, 1, 1],
      " RHS_true =", rhs_true[0, 0, 1, 1],
      " RHS_junk =", rhs_junk[0, 0, 1, 1])
print()

# `∂₁ h₁₁ = -2 f₁ f₁₁` has a kink at the origin since `f₁₁ = 1 + 6δ|y₁|`.
def d1h11(t):
    yy = np.array([t, 0.0, 0.0])
    hh, _, _ = induce(*jet(yy))
    return -(2.0 * fa(yy, 0) * fab(yy, 0, 0))

t = 1e-6
left = (d1h11(0.0) - d1h11(-t)) / t
right = (d1h11(t) - d1h11(0.0)) / t
print("∂₁ h₁₁ at the origin, one-sided derivatives:", left, "and", right)
print("difference:", abs(left - right))
