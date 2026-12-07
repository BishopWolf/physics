"""Numerical check of the two published curvature identities of the slice.

The target `WeakCosmicCensorship.codazzi` asserts, at a point of a slice,

    sum_ABCD R_ABCD J^A_a J^B_b J^C_c n^D = covDeriv3 h k a b c - covDeriv3 h k b a c

with `h` the induced metric, `k` the second fundamental form, `J` the Jacobian of the immersion and
`n` the unit normal.  Everything on both sides is computed here from `g` and `iota` alone, by central
differences, for two configurations:

  (a) flat ambient space, a curved slice  -- the left side vanishes identically, so this checks that
      the right side (the induced connection, `k` and `covDeriv3`) is built correctly;
  (b) a curved ambient metric and a slice that is not a coordinate plane -- both sides are nonzero.

The statement is not under test in (a); it is a sanity check on the machinery.  In (b) the two sides
must agree to the accuracy of the differences.

The same two configurations also check the published Gauss identity
`WeakCosmicCensorship.gauss_curvature_lowered_c3`, whose right side pairs the intrinsic curvature of
the induced metric with the quadratic term of the second fundamental form; that is where the sign
convention of `k` is fixed, since it enters as `k_ac k_bd - k_ad k_bc`.

Two relations sometimes assumed in this development are checked as well, because neither is an
identity: `k_bc = -1/2 (d_n g)(J_b, J_c)`, and the normal contraction of the ambient Christoffel
against a frame leg and the normal.  Both are reported, and both fail.  Run with

    python3 scripts/checks/check_curvature_identities.py
"""
import itertools

import numpy as np

N = 4
STEP = 1e-3          # central-difference step in the chart coordinates
SQRT_STEP = 1e-3     # step in the slice coordinates


# --------------------------------------------------------------------------- metrics

def flat():
    eta = np.diag([-1.0, 1.0, 1.0, 1.0])
    return lambda y: eta


def curved():
    """A generic analytic Lorentzian metric: Minkowski plus a small smooth perturbation."""
    def g(y):
        M = flat()(y).copy()
        for A in range(N):
            for B in range(N):
                phase = 0.7 * y[A] + 1.3 * y[B] + 0.5 * A - 0.9 * B
                M[A, B] += 0.15 * np.cos(phase) * np.exp(-0.3 * np.dot(y, y))
        return 0.5 * (M + M.T)      # a metric must be symmetric
    return g


def parabolic_slice(x):
    """t = c + |x|^2 / 4 as a graph over the spatial coordinates."""
    return np.array([0.25 * np.dot(x, x), x[0], x[1], x[2]])


# --------------------------------------------------------------------------- chart calculus

def d4(F, y, k, step=STEP):
    """Central difference in the k-th chart coordinate."""
    e = np.zeros(N); e[k] = step
    return (F(y + e) - F(y - e)) / (2 * step)


def d3(F, x, k, step=SQRT_STEP):
    """Central difference in the k-th slice coordinate."""
    e = np.zeros(3); e[k] = step
    return (F(x + e) - F(x - e)) / (2 * step)


def christoffel_ambient(g, y):
    G = np.zeros((N, N, N))
    gi = np.linalg.inv(g(y))
    dg = np.zeros((N, N, N))          # dg[k][A][B] = d_k g_AB
    for k in range(N):
        dg[k] = d4(g, y, k)
    for A in range(N):
        for B in range(N):
            for C in range(N):
                G[A, B, C] = 0.5 * sum(gi[A, D] * (dg[B][D, C] + dg[C][D, B] - dg[D][B, C])
                                       for D in range(N))
    return G


def riemann_lower(g, y):
    """R_ABCD = sum_e g_Ae riemann^e_BCD with the chart convention of the development."""
    G = christoffel_ambient(g, y)
    dG = np.zeros((N, N, N, N))       # dG[k][A][B][C] = d_k Gamma^A_BC
    for k in range(N):
        dG[k] = d4(lambda z, k=k: christoffel_ambient(g, z), y, k)
    R = np.zeros((N, N, N, N))
    for A, B, C, D in itertools.product(range(N), repeat=4):
        R[A, B, C, D] = (dG[C][A, D, B] - dG[D][A, C, B]
                         + sum(G[A, C, E] * G[E, D, B] - G[A, D, E] * G[E, C, B]
                               for E in range(N)))
    # lower the first index
    gmat = g(y)
    return np.einsum('Ae,eBCD->ABCD', gmat, R)


# --------------------------------------------------------------------------- the slice

def frame(iota, x):
    return np.array([d3(iota, x, k) for k in range(3)]).T      # 4 x 3


def unit_normal(g, iota, x):
    J = frame(iota, x)
    W = g(iota(x))
    rng = np.random.default_rng(7)
    r = rng.normal(size=N)
    # Gram matrix of the frame and orthogonalise r against it, in the metric W
    Gram = J.T @ W @ J
    coeff = np.linalg.solve(Gram, J.T @ W @ r)
    perp = r - J @ coeff
    scale = np.sqrt(-perp @ W @ perp)
    return perp / scale


def second_fund(g, iota, n, x):
    J = frame(iota, x)
    G = christoffel_ambient(g, iota(x))
    k = np.zeros((3, 3))
    for a in range(3):
        for b in range(3):
            dJ = d3(lambda y, a=a, b=b: frame(iota, y)[:, b], x, a)   # d_a J_b in the chart
            cov = dJ + np.einsum('ACD,C,D->A', G, J[:, a], J[:, b])
            k[a, b] = -cov @ g(iota(x)) @ n
    return k


def induced_metric(g, iota, x):
    J = frame(iota, x)
    return J.T @ g(iota(x)) @ J


def christoffel3(h, x):
    """Chart Christoffel symbols of a field of 3x3 matrices."""
    def dh(k):
        e = np.zeros(3); e[k] = SQRT_STEP
        return (h(x + e) - h(x - e)) / (2 * SQRT_STEP)
    hi = np.linalg.inv(h(x))
    d = [dh(k) for k in range(3)]
    G = np.zeros((3, 3, 3))
    for a in range(3):
        for b in range(3):
            for c in range(3):
                G[a, b, c] = 0.5 * sum(hi[a, e] * (d[b][e, c] + d[c][e, b] - d[e][b, c])
                                       for e in range(3))
    return G


def cov_deriv3(h, k, x, a, b, c):
    """covDeriv3 h k a b c x from the development."""
    G = christoffel3(h, x)
    dk = d3(lambda y, b=b, c=c: k(y)[b, c], x, a)
    return dk - sum(G[d, a, b] * k(x)[d, c] for d in range(3)) \
              - sum(G[d, a, c] * k(x)[b, d] for d in range(3))


# --------------------------------------------------------------------------- the check

def run(label, g, iota, x):
    J = frame(iota, x)
    n = unit_normal(g, iota, x)
    R = riemann_lower(g, iota(x))
    h = lambda y: induced_metric(g, iota, y)
    kk = lambda y: second_fund(g, iota, unit_normal(g, iota, y), y)

    lhs = lambda a, b, c: sum(R[A, B, C, D] * J[A, a] * J[B, b] * J[C, c] * n[D]
                              for A, B, C, D in itertools.product(range(N), repeat=4))
    rhs = lambda a, b, c: cov_deriv3(h, kk, x, a, b, c) - cov_deriv3(h, kk, x, b, a, c)

    scale = max(abs(lhs(a, b, c)) for a, b, c in itertools.product(range(3), repeat=3))
    scale = max(scale, max(abs(rhs(a, b, c)) for a, b, c in itertools.product(range(3), repeat=3)))
    worst = 0.0
    for a, b, c in itertools.product(range(3), repeat=3):
        worst = max(worst, abs(lhs(a, b, c) - rhs(a, b, c)))
    rel = worst / scale if scale > 0 else 0.0
    print(f"{label}: max |LHS - RHS| = {worst:.3e}   scale = {scale:.3e}   relative = {rel:.3e}")
    # both sides can vanish identically (flat ambient), where a relative measure is meaningless
    return worst if scale < 1e-6 else rel


def shape_pairing(g, iota, x):
    """Compare k with the proposed -1/2 (d_n g)(J_b, J_c)."""
    J = frame(iota, x)
    n = unit_normal(g, iota, x)
    k = second_fund(g, iota, n, x)
    y = iota(x)
    dg = [d4(g, y, D) for D in range(N)]
    pairing = np.zeros((3, 3))
    for b in range(3):
        for c in range(3):
            val = sum(dg[D][A, B] * n[D] * J[A, b] * J[B, c]
                      for A in range(N) for B in range(N) for D in range(N))
            pairing[b, c] = -0.5 * val
    worst = np.max(np.abs(k - pairing))
    scale = max(np.max(np.abs(k)), np.max(np.abs(pairing)))
    print(f"    k vs -1/2 d_n g: max |k - pairing| = {worst:.3e}   scale = {scale:.3e}")
    return worst / scale if scale > 1e-6 else 0.0


def normal_contraction(g, iota, x):
    """Compare sum_BD J^B_b n^D sum_E g_cE Gamma^E_BD with k_bc."""
    J = frame(iota, x)
    n = unit_normal(g, iota, x)
    k = second_fund(g, iota, n, x)
    W = g(iota(x))
    G = christoffel_ambient(g, iota(x))
    lhs = np.zeros((3, 3))
    for b in range(3):
        for c in range(3):
            lhs[b, c] = sum(J[B, b] * n[D] * sum(W[c, E] * G[E, B, D] for E in range(N))
                             for B in range(N) for D in range(N))
    worst = np.max(np.abs(lhs - k))
    scale = max(np.max(np.abs(k)), np.max(np.abs(lhs)))
    print(f"    sum J n Gamma_cBD vs k: max diff = {worst:.3e}   scale = {scale:.3e}")
    return worst / scale if scale > 1e-6 else 0.0


def riemann3_tensor(h, x):
    """The chart curvature of a 3x3 metric field: riemann3 h a b c d x."""
    G = christoffel3(h, x)
    dG = [d3(lambda z, k=k: christoffel3(h, z), x, k) for k in range(3)]
    R = np.zeros((3, 3, 3, 3))
    for a, b, c, d in itertools.product(range(3), repeat=4):
        R[a, b, c, d] = (dG[c][a, d, b] - dG[d][a, c, b]
                         + sum(G[a, c, e] * G[e, d, b] - G[a, d, e] * G[e, c, b]
                               for e in range(3)))
    return R


def gauss_check(label, g, iota, x):
    """The published Gauss identity, both sides from g and iota."""
    J = frame(iota, x)
    n = unit_normal(g, iota, x)
    R = riemann_lower(g, iota(x))
    h = induced_metric(g, iota, x)
    k = second_fund(g, iota, n, x)
    R3 = riemann3_tensor(lambda y: induced_metric(g, iota, y), x)
    lower3 = np.einsum('ae,ebcd->abcd', h, R3)

    lhs = lambda a, b, c, d: sum(R[A, B, C, D] * J[A, a] * J[B, b] * J[C, c] * J[D, d]
                                 for A, B, C, D in itertools.product(range(N), repeat=4))
    rhs = lambda a, b, c, d: (lower3[a, b, c, d] + k[a, c] * k[b, d] - k[a, d] * k[b, c])
    worst = 0.0
    scale = 0.0
    for a, b, c, d in itertools.product(range(3), repeat=4):
        worst = max(worst, abs(lhs(a, b, c, d) - rhs(a, b, c, d)))
        scale = max(scale, abs(lhs(a, b, c, d)), abs(rhs(a, b, c, d)))
    rel = worst / scale if scale > 1e-6 else 0.0
    print(f"{label}: max |LHS - RHS| = {worst:.3e}   scale = {scale:.3e}   relative = {rel:.3e}")
    return worst if scale < 1e-6 else rel


def main():
    x = np.array([0.21, -0.13, 0.17])
    print("Codazzi-Mainardi, both sides from g and iota by central differences")
    print(f"chart step {STEP}, slice step {SQRT_STEP}, point {x}\n")
    a = run("(a) flat ambient, curved slice ", flat(), parabolic_slice, x)
    b = run("(b) curved ambient, curved slice", curved(), parabolic_slice, x)
    print()
    print("the proposed pairing k = -1/2 (d_n g)(J, J):")
    pa = shape_pairing(flat(), parabolic_slice, x)
    pb = shape_pairing(curved(), parabolic_slice, x)
    print("the normal contraction of the ambient Christoffel, sum_BD J^B_b n^D Gamma_cBD vs k:")
    na = normal_contraction(flat(), parabolic_slice, x)
    nb = normal_contraction(curved(), parabolic_slice, x)
    print()
    print()
    print("the published Gauss identity (gauss_curvature_lowered_c3):")
    ga = gauss_check("(a) flat ambient, curved slice ", flat(), parabolic_slice, x)
    gb = gauss_check("(b) curved ambient, curved slice", curved(), parabolic_slice, x)
    print()
    tol = 5e-3
    ok = max(a, b) < tol
    print("PASS: " if ok else "FAIL: ", end="")
    print("the two sides of the Codazzi statement agree, so the statement holds numerically."
          if ok else "the two sides disagree -- the statement is in doubt.")
    okg = max(ga, gb) < tol
    print("      Gauss: " + ("the two sides agree, so the stated Gauss identity holds."
                             if okg else "the two sides disagree -- the Gauss statement is in doubt."))
    if max(na, nb) < tol:
        print("      the contracted identity sum_BD J^B_b n^D Gamma_cBD = k_bc does hold.")
    else:
        print("      the contracted identity sum_BD J^B_b n^D Gamma_cBD = k_bc does NOT hold.")
    if max(pa, pb) > 0.1:
        print("NOTE: the pairing k = -1/2 (d_n g)(J, J) is NOT an identity -- it fails where the")
        print("      ambient metric is flat (d_n g = 0 there) while the slice is curved (k != 0).")


if __name__ == "__main__":
    main()
