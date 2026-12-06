"""Numerical check of the lowered Gauss identity on a tilted slice of Schwarzschild.

The identity is the right-hand side of `WeakCosmicCensorship.gauss_curvature_lowered_c3`: for an
immersion `ι` of a slice with unit timelike normal `n`,

    Σ_{ABCD} R_{ABCD}(ι x) J^A_a J^B_b J^C_c J^D_d
      = Σ_e h_ae R³^e{}_{bcd}(x) + K_ac K_bd - K_ad K_bc,

with `R` the ambient Riemann tensor of a genuinely curved metric (not the flat one of
`check_gauss_lowered_c3.py`), `h = Jᵀ g J` the induced metric and `K` the second fundamental form of
`secondFundForm`, `-g_{AB}(∂_a∂_bι^A + Γ^A_{CD}∂_aι^C∂_bι^D)n^B`.

The slice is the graph `t = τ`, `r = 3M + β τ + γ τ³/6` through `r = 3M`: a hypersurface tilted
relative to the constant-`t` slices, with an adjustable third derivative `γ`.  It is spacelike --
so it has a unit timelike normal -- exactly when `β > 1 - 2M/r = 1/3`, and both tilts below are
inside that range.  Everything is computed in exact rational and trigonometric arithmetic, at
`τ = 0`, `θ = π/2`, `φ = 0`, and residuals are reported as floats.

Four points are checked.

* The identity holds: `max |LHS - RHS|` is zero for every one of the 81 index combinations.
* The sign of the quadratic term is the one stated: exchanging `k_ac k_bd` and `k_ad k_bc` breaks
  the equality.
* The ambient tables are right: the Ricci tensor vanishes and the Kretschmann scalar is `48M²/r⁶`.
* The third jet drops out, which is what the `C³` hypothesis is about.  The last configuration has
  the same two-jet at the point as the first and a different third derivative of `ι` (`γ = 3`), and
  reports exactly the same ambient side, the same `K ∧ K` and the same intrinsic term, the residual
  still zero: the third derivatives of the immersion cancel inside `∑_e h_ae R³^e{}_{bcd}` by the
  symmetry of the mixed partials.  Without that symmetry -- `C²` of `ι` -- the two `pd3` terms of
  `riemann3` are Lean's junk value `0` instead, which is the failure `check_gauss_lowered_c3.py`
  exhibits.

Run with `python3 scripts/checks/check_gauss_identity_schwarzschild.py`.
"""
import sympy as sp

M = sp.Integer(1)     # mass
R0 = 3 * M            # areal radius the slice passes through
# (β, γ): dt = dτ, dr = β dτ + γ τ²/2 dτ; spacelike iff β > 1/3 here
CONFIGS = [(sp.Rational(1, 2), 0), (sp.Integer(1), 0), (sp.Rational(1, 2), 3)]
TAU, Y1, Y2 = sp.symbols('tau y1 y2', real=True)
YS = (TAU, Y1, Y2)

t, r, th, ph = sp.symbols('t r theta phi', real=True)
X = [t, r, th, ph]

# --- the ambient metric ----------------------------------------------------
f = 1 - 2 * M / r
G = sp.Matrix([[-f, 0, 0, 0],
               [0, 1 / f, 0, 0],
               [0, 0, r ** 2, 0],
               [0, 0, 0, r ** 2 * sp.sin(th) ** 2]])
GI = sp.diag(-1 / f, f, r ** -2, r ** -2 / sp.sin(th) ** 2)


def Gamma(a, b, c):
    """Lean's `christoffel g a b c`, i.e. `Γᵃ_{bc} = ½ gᵃᵈ(∂_b g_{dc} + ∂_c g_{bd} - ∂_d g_{bc})`."""
    return sp.Rational(1, 2) * sum(
        GI[a, d] * (sp.diff(G[d, c], X[b]) + sp.diff(G[b, d], X[c]) - sp.diff(G[b, c], X[d]))
        for d in range(4))


Gam = [[[sp.simplify(Gamma(a, b, c)) for c in range(4)] for b in range(4)] for a in range(4)]


def riemann(a, b, c, d):
    """Lean's `riemann g a b c d`."""
    return (sp.diff(Gam[a][d][b], X[c]) - sp.diff(Gam[a][c][b], X[d])
            + sum(Gam[a][c][e] * Gam[e][d][b] for e in range(4))
            - sum(Gam[a][d][e] * Gam[e][c][b] for e in range(4)))


# the fully lowered ambient tensor, computed once: `riemannLower g a b c d`
RLOW = [[[[sp.simplify(sum(G[a, e] * riemann(e, b, c, d) for e in range(4)))
           for d in range(4)] for c in range(4)] for b in range(4)] for a in range(4)]

POINT = {TAU: 0, Y1: sp.pi / 2, Y2: 0}
SPACETIME_POINT = {t: 0, r: R0, th: sp.pi / 2, ph: 0}


def val(e):
    return complex(sp.N(e.subs(POINT), 30))


def slice(beta, gamma):
    """Everything the identity needs on the slice `t = τ`, `r = R0 + β τ + γ τ³/6`."""
    IOTA = [TAU, R0 + beta * TAU + gamma * TAU ** 3 / 6, Y1, Y2]
    sub = {t: IOTA[0], r: IOTA[1], th: IOTA[2], ph: IOTA[3]}
    dIOTA = [[sp.diff(IOTA[A], y) for y in YS] for A in range(4)]
    ddIOTA = [[[sp.diff(IOTA[A], y, z) for z in YS] for y in YS] for A in range(4)]
    G_s = G.subs(sub)
    Gam_s = [[[sp.simplify(Gam[a][b][c].subs(sub)) for c in range(4)]
              for b in range(4)] for a in range(4)]

    H = sp.Matrix(3, 3, lambda a, b: sp.simplify(
        sum(G_s[A, B] * dIOTA[A][a] * dIOTA[B][b]
            for A in range(4) for B in range(4))))
    HI = sp.simplify(H.inv())

    def dh(a, b, c):
        return sp.diff(H[a, b], YS[c])

    def Gamma3(a, b, c):
        """Lean's `christoffel3 H a b c`."""
        return sp.Rational(1, 2) * sum(
            HI[a, d] * (dh(d, c, b) + dh(b, d, c) - dh(b, c, d)) for d in range(3))

    G3 = [[[sp.simplify(Gamma3(a, b, c)) for c in range(3)] for b in range(3)]
          for a in range(3)]

    def riemann3(a, b, c, d):
        """Lean's `riemann3 H a b c d`."""
        return (sp.diff(G3[a][d][b], YS[c]) - sp.diff(G3[a][c][b], YS[d])
                + sum(G3[a][c][e] * G3[e][d][b] for e in range(3))
                - sum(G3[a][d][e] * G3[e][c][b] for e in range(3)))

    # the unit normal: g(n, J_a) = 0 and g(n, n) = -1
    Amat = sp.Matrix(3, 4, lambda a, B: sum(G_s[C, B] * dIOTA[C][a] for C in range(4)))
    nulls = Amat.nullspace()
    assert len(nulls) == 1, "the normal is not unique"
    v = sp.simplify(nulls[0])
    n = (v / sp.sqrt(-sp.simplify((v.T * G_s * v)[0]))).applyfunc(sp.simplify)

    # `secondFundForm`, including the term in the second derivatives of ι
    K = sp.Matrix(3, 3, lambda a, b: sp.simplify(
        -sum(G_s[A, B] * (ddIOTA[A][a][b]
                          + sum(Gam_s[A][C][D] * dIOTA[C][a] * dIOTA[D][b]
                                for C in range(4) for D in range(4))) * n[B]
             for A in range(4) for B in range(4))))

    lhs = {}
    rhs = {}
    rhs_swapped = {}
    intr = {}
    quad = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    lhs[(a, b, c, d)] = sp.simplify(
                        sum(RLOW[A][B][C][D].subs(sub) * dIOTA[A][a] * dIOTA[B][b]
                            * dIOTA[C][c] * dIOTA[D][d]
                            for A in range(4) for B in range(4)
                            for C in range(4) for D in range(4)))
                    intr[(a, b, c, d)] = sp.simplify(
                        sum(H[a, e] * riemann3(e, b, c, d) for e in range(3)))
                    quad[(a, b, c, d)] = sp.simplify(
                        K[a, c] * K[b, d] - K[a, d] * K[b, c])
                    rhs[(a, b, c, d)] = sp.simplify(intr[(a, b, c, d)] + quad[(a, b, c, d)])
                    rhs_swapped[(a, b, c, d)] = sp.simplify(
                        intr[(a, b, c, d)] - quad[(a, b, c, d)])
    return dict(H=H, n=n, K=K, lhs=lhs, rhs=rhs, intr=intr, quad=quad,
                swapped=rhs_swapped, nn=sp.simplify((n.T * G_s * n)[0]),
                third=sp.simplify(sp.diff(IOTA[1], TAU, TAU, TAU)))


# --- the ambient curvature, checked against the closed forms --------------
ric = [sp.simplify(sum(riemann(a, b, a, d) for a in range(4))) for b in range(4) for d in range(4)]
kret = sp.simplify(sum(RLOW[a][b][c][d] * RLOW[a2][b2][c2][d2]
                       * GI[a, a2] * GI[b, b2] * GI[c, c2] * GI[d, d2]
                       for a in range(4) for b in range(4) for c in range(4) for d in range(4)
                       for a2 in range(4) for b2 in range(4) for c2 in range(4)
                       for d2 in range(4)))
print("ambient Ricci at the point          :",
      max(abs(complex(sp.N(e.subs(SPACETIME_POINT), 30))) for e in ric))
print("ambient Kretschmann at the point    :", complex(sp.N(kret.subs(SPACETIME_POINT), 30)),
      "  expected 48M²/r⁶ =", 48 * float(M) ** 2 / float(R0) ** 6)
print()

for beta, gamma in CONFIGS:
    d = slice(beta, gamma)
    H, K, lhs, rhs, intr, quad = d["H"], d["K"], d["lhs"], d["rhs"], d["intr"], d["quad"]
    print("tilt β =", beta, " third derivative γ =", gamma, " r at τ=0 =", R0,
          " (spacelike iff β > 1/3)")
    print("  h at the point                 :",
          [round(val(H[a, b]).real, 12) for a in range(3) for b in range(3)])
    print("  g(n, n) at the point           :", val(d["nn"]))
    print("  ∂³_τ r at the point            :", d["third"])
    print("  max |LHS|                      :", max(abs(val(lhs[k])) for k in lhs))
    print("  max |RHS|                      :", max(abs(val(rhs[k])) for k in rhs))
    print("  max |intrinsic term|           :", max(abs(val(intr[k])) for k in intr))
    print("  max |K ∧ K|                    :", max(abs(val(quad[k])) for k in quad))
    print("  max |LHS - RHS|                :", max(abs(val(lhs[k] - rhs[k])) for k in lhs))
    print("  max |LHS - RHS|, sign of K ∧ K reversed :",
          max(abs(val(lhs[k] - d["swapped"][k])) for k in lhs))
    print()
