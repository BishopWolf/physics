# A Machine-Checked Solution Theory of General Relativity and Its Alternatives

**Alex Vergara Gil**

21 November 2026; revised 25 November 2026

> **Revision note.** This version adds the horizon-regular ingoing
> Eddington–Finkelstein chart, the Kerr, Reissner–Nordström, FLRW and
> linearized-gravity results, and an expanded numerical cross-check. The
> machine-checked development is maintained upstream; this repository carries
> the copy, the numerical pass and this account. A companion paper isolates
> the Cauchy problem and the remaining existence theory.

---

## Abstract

General relativity is usually presented through its curvature tensors, but the
physical content of a solution lies in the passage from a line element to the
field equations it satisfies. We report a machine-checked development of that
passage for a family of exact spacetimes. Starting from the metric and its
inverse, the Christoffel symbols, Riemann tensor, Ricci tensor, scalar curvature
and Einstein tensor are computed by differentiation and contraction. The
resulting solution theory covers Schwarzschild, Schwarzschild–de Sitter, Kerr,
Reissner–Nordström, FLRW and the interior Schwarzschild sphere, and it recovers
the Friedmann equations and the linearized Einstein equations in the
appropriate limits.

The central physical result concerns the cosmological constant. In
Schwarzschild–de Sitter spacetime, $\Lambda$ enters every independent Riemann
component, yet the electric part of the Weyl tensor is
$\mathrm{diag}(0,-2M/r^3,M/r^3,M/r^3)$, exactly as in Schwarzschild. The
cosmological constant changes the Ricci tensor and the Kretschmann scalar, but
not the free gravitational field. For Schwarzschild we also give the ingoing
Eddington–Finkelstein chart, in which the metric and its inverse remain finite
and nondegenerate at $r=2M$; the horizon is a coordinate singularity of the
static chart, not a curvature singularity.

The development includes the ADM constraints, local existence of geodesics, and
a one-dimensional wave Cauchy theorem with an energy uniqueness argument. It
also contains the field equations or exact reductions of sixteen alternative
theories. Every statement is machine-checked: each one follows from its
hypotheses on the standard foundations of mathematics, with no assumption
specific to this work. An independent
numerical pass evaluates the same tensors in double precision and reproduces
the closed forms at the $10^{-6}$ level.

**Keywords:** general relativity · exact solutions · cosmological constant ·
black holes · Cauchy problem · alternative theories of gravity · formal
verification

---

## 1. Introduction

Curvature algebra is only the grammar of general relativity. The physical
question is whether a given line element actually solves the field equations,
and what geometry it describes. A calculation that defines the Riemann tensor
and then assumes the components of Schwarzschild's curvature verifies
bookkeeping, not physics. The content of a solution is the chain

$$
g_{\mu\nu}\;\longrightarrow\;\Gamma^\rho{}_{\mu\nu}
\;\longrightarrow\;R^\rho{}_{\sigma\mu\nu}
\;\longrightarrow\;\mathrm{Ric}_{\mu\nu}
\;\longrightarrow\;S\;\longrightarrow\;G_{\mu\nu},
$$

with every derivative and contraction carried out from the metric itself.

This paper reports a development that closes that chain for the static,
spherically symmetric family and for several further exact solutions, and
contrasts the results with the alternative theories usually discussed as
replacements for general relativity. The main contributions are:

1. **Exact solution theory from the line element.** For Schwarzschild and
   Schwarzschild–de Sitter, all independent Riemann components, the Ricci
   tensor, the scalar curvature and the Einstein tensor are derived directly
   from the metric. For Schwarzschild–de Sitter the result is
   $\mathrm{Ric}=\Lambda g$, $S=4\Lambda$, $G=-\Lambda g$; at
   $\Lambda=0$ it reduces to Schwarzschild's vacuum solution.
2. **The cosmological constant and the Weyl tensor.** The electric part of the
   Weyl tensor of Schwarzschild–de Sitter is proved to equal that of
   Schwarzschild for every $\Lambda$. The de Sitter contribution is pure
   trace: it changes the Ricci tensor but not the free gravitational field.
3. **A horizon-regular chart.** The ingoing Eddington–Finkelstein metric and
   its inverse are given explicitly, the metric is certified as a nondegenerate
   tensor at $r=2M$, and its coordinate Ricci tensor is proved flat directly
   from the EF components, including at the horizon. This removes the
   $f\neq0$ restriction for the metric and Ricci tensor, while leaving the full
   Riemann transfer and the maximal extension as separate problems.
4. **Further exact solutions and limits.** Kerr is proved Ricci flat in
   Boyer–Lindquist coordinates; Reissner–Nordström satisfies the
   Einstein–Maxwell equations; FLRW is equivalent to the Friedmann equations;
   and the linearized Einstein tensor reduces to
   $-\tfrac12\Box\bar h$ in Lorenz gauge.
5. **Initial-value and alternative-theory layers.** The ADM constraints,
   geodesic local existence, a wave Cauchy model, and the field equations or
   exact reductions of sixteen alternative theories are developed alongside
   the exact solutions.
6. **Independent numerical and formal checks.** A double-precision Vulkan pass
   evaluates the same tensors from the same metrics, while every symbolic
   statement is machine-checked from its hypotheses.

## 2. The gap

A survey of the relevant repositories (November 2026) motivates the scope.

| Repository | Contents | Physics / GR |
| --- | --- | --- |
| `anthropics/formal-math` | self-contained machine-checked projects (zeta zeros, 3SUM-APSP, ETH) | none |
| `anthropics/fermats-last-theorem` | complete machine-checked proof of Fermat's Last Theorem | none |
| `openai/ten-proofs` | machine-checked certificates for ten results | none |
| `openai/math` | 722 manuscripts, 162 with machine-checked proofs | none |
| `leanprover-community/physlib` | classical mechanics, EM, QFT, QM, relativity | special-relativistic kinematics and representation theory; a development branch adds the material reported here |
| HepLean | particles, gauge theory, spinors | not gravitation |
| `TataSatyaPratheek/mathematical-physics-lean` | dimension-parametric Einstein tensor and field equations | conditional on 365 unproved assumptions; the trust surface is the assumptions, not the derivations |
| QIQT (Zenodo 20837810) | conditional derivation of the field equations from an information bound | explicitly conditional |

Two conclusions follow. First, curvature *definitions* are not the bottleneck.
Second, no surveyed project proves that a black-hole metric solves the vacuum
equations: Schwarzschild appears, where it appears at all, as an unproved
claim. The gap is the passage from definitions to solutions, and that is what
this development addresses.

## 3. From a line element to a field equation

The starting point is a four-dimensional metric $g_{\mu\nu}$ and its inverse
$g^{\mu\nu}$, with signature $(-,+,+,+)$. The Levi-Civita connection is

$$
\Gamma^\rho{}_{\mu\nu}
=\frac12 g^{\rho\sigma}
\left(\partial_\mu g_{\sigma\nu}
+\partial_\nu g_{\sigma\mu}
-\partial_\sigma g_{\mu\nu}\right),
$$

the Riemann tensor is

$$
R^\rho{}_{\sigma\mu\nu}
=\partial_\mu\Gamma^\rho{}_{\nu\sigma}
-\partial_\nu\Gamma^\rho{}_{\mu\sigma}
+\Gamma^\rho{}_{\mu\lambda}\Gamma^\lambda{}_{\nu\sigma}
-\Gamma^\rho{}_{\nu\lambda}\Gamma^\lambda{}_{\mu\sigma},
$$

and the Ricci tensor, scalar curvature and Einstein tensor are

$$
\mathrm{Ric}_{\sigma\nu}=R^\rho{}_{\sigma\rho\nu},
\qquad
S=g^{\sigma\nu}\mathrm{Ric}_{\sigma\nu},
\qquad
G_{\mu\nu}=\mathrm{Ric}_{\mu\nu}-\frac12 S\,g_{\mu\nu}.
$$

For a candidate metric, the calculation is therefore mechanical: differentiate
the components, invert the metric, contract, and compare with the required
field equation. The development follows exactly this route. A constant metric
gives $\Gamma=R=\mathrm{Ric}=S=G=0$, so Minkowski is a computed vacuum
solution rather than an assumption. For a curved metric, the same code
evaluates the connection and its derivatives and then contracts.

The metric and its inverse are kept together as a single object, with the proof
that their product is the identity. This matters physically: a contraction
$g^{\mu\nu}T_{\mu\nu}$ is only meaningful with the inverse of the metric that
actually appears in the line element. The curvature interface also carries the
algebraic symmetries of a Riemann tensor, so a tensor that fails antisymmetry
or the first Bianchi identity cannot be passed off as curvature.

### 3.1 Verification

The derivation is machine-checked. No statement is assumed: each claim follows
from its hypotheses, and every step rests on the standard foundations of
mathematics. The mathematical statements are the ones in the text; the
bookkeeping of the check is maintained with the source and is not part of this
account.

## 4. Results

### 4.1 Curvature calculus

For any metric satisfying the curvature interface, the Einstein tensor is
symmetric, and its trace is

$$
g^{ij}G_{ij}=\left(1-\frac n2\right)S.
$$

In four dimensions this gives the standard equivalence
$G=0\iff\mathrm{Ric}=0$: a vacuum solution can be characterised either by the
vanishing of the Einstein tensor or by Ricci flatness. The first Bianchi
identity is part of the curvature interface, and antisymmetry in the first pair
is derived from the other symmetries rather than assumed.

### 4.2 The initial-value problem

On a spacelike slice $\Sigma$ with induced metric $h_{ij}$ and extrinsic
curvature $K_{ij}$, the vacuum constraints are

$$
H={}^{3}R+(\operatorname{tr}K)^2-K_{ij}K^{ij}=0,
\qquad
M_i=\nabla_j K^i{}_j-\nabla_i\operatorname{tr}K=0.
$$

The first is the Hamiltonian constraint; the second is the momentum
constraint. At a moment of time symmetry, $K=0$, the Hamiltonian constraint
reduces to ${}^{3}R=0$, so a scalar-flat slice is vacuum data. Under maximal
slicing, $\operatorname{tr}K=0$, it becomes
${}^{3}R=K_{ij}K^{ij}$. Flat space with $K=0$ satisfies both constraints,
while flat space with $K=\mathrm{diag}(1,1,0)$ has $H=2$: the constraints
are not automatic.

The general existence theory for these data is the subject of the companion
paper. The founding local-existence and maximal-development papers are
Choquet-Bruhat [13] and Choquet-Bruhat–Geroch [7]; [14] is Choquet-Bruhat's
arXiv historical account, and [15] is her later book treatment. Here the
constraints are used as the initial-value layer that the exact solutions must
satisfy. The manifold wrapper also carries isometric chart
transitions: on an overlap, the induced spatial metric and the ADM data are
proved compatible, while arbitrary multi-chart atlas gluing remains outside.
A regular exterior Schwarzschild chart gives a concrete manifold-level
instance with the curved time-symmetric slice.

### 4.3 Geodesics

A geodesic $x^\mu(\lambda)$ satisfies

$$
\frac{d^2x^\mu}{d\lambda^2}
+\Gamma^\mu{}_{\rho\sigma}
\frac{dx^\rho}{d\lambda}
\frac{dx^\sigma}{d\lambda}=0.
$$

Writing this as a first-order system in $(x,\dot x)$, Picard–Lindelöf gives
local existence from every initial position and velocity, and local uniqueness
under a Lipschitz condition. In flat space the solutions are the straight lines
$x^\mu(\lambda)=x^\mu_0+\lambda v^\mu_0$. This is local existence for test
particles, not for the gravitational field.

### 4.4 Schwarzschild geometry

The Schwarzschild line element is

$$
ds^2=-f(r)\,dt^2+\frac{dr^2}{f(r)}
+r^2\left(d\theta^2+\sin^2\theta\,d\varphi^2\right),
\qquad
f(r)=1-\frac{2M}{r}.
$$

The horizon is at $r=2M$. The curvature scalar
$K=R_{\rho\sigma\mu\nu}R^{\rho\sigma\mu\nu}=48M^2/r^6$ is finite there, so
the horizon is not a curvature singularity; it is a coordinate singularity of
the $(t,r)$ chart. The physical curvature is best displayed in an orthonormal
frame, where the electric part of the Weyl tensor is

$$
\mathrm{diag}\left(0,-\frac{2M}{r^3},\frac{M}{r^3},\frac{M}{r^3}\right).
$$

This is the tidal field of a mass $M$: radial and angular eigenvalues of
opposite sign, with zero trace. The corresponding coordinate components,
obtained by differentiating the metric's Christoffel symbols, are:

| Component | Value |
| --- | --- |
| $R^t{}_{rtr}$ | $2M/(r^3f)$ |
| $R^t{}_{\theta t\theta}$ | $-M/r$ |
| $R^t{}_{\varphi t\varphi}$ | $-(M/r)\sin^2\theta$ |
| $R^r{}_{\theta r\theta}$ | $-M/r$ |
| $R^r{}_{\varphi r\varphi}$ | $-(M/r)\sin^2\theta$ |
| $R^\theta{}_{\varphi\theta\varphi}$ | $(2M/r)\sin^2\theta$ |

Contracting gives $\mathrm{Ric}=0$, $S=0$ and $G=0$. The derivation uses
the metric itself; no hand-supplied Riemann table enters the final statement.

The static chart hides the regular horizon. In ingoing
Eddington–Finkelstein coordinates $(v,r,\theta,\varphi)$, with
$v=t+r_*$ and $dr_*/dr=1/f$, the line element becomes

$$
ds^2=-f(r)\,dv^2+2\,dv\,dr
+r^2\left(d\theta^2+\sin^2\theta\,d\varphi^2\right).
$$

The inverse has the simple form

$$
g^{vv}=0,\qquad g^{vr}=g^{rv}=1,\qquad g^{rr}=f(r),
$$

with the angular entries $r^{-2}$ and
$r^{-2}\sin^{-2}\theta$. At $r=2M$, where $f=0$, the metric components
satisfy

$$
g_{rr}=0,\qquad g^{rr}=0,\qquad g_{vr}=1.
$$

The vanishing of the $rr$ component does not make the metric degenerate: the
cross term $g_{vr}=1$ keeps the determinant nonzero. This is the precise
sense in which the Eddington–Finkelstein chart removes the horizon obstruction.
It still excludes the curvature singularity $r=0$ and the polar axis
$\sin\theta=0$. The full Riemann computation above remains in Schwarzschild
coordinates, but the coordinate Ricci tensor is also proved to vanish directly
from the EF components, with no $f\neq0$ hypothesis, including at $r=2M$.

### 4.5 Schwarzschild–de Sitter for general $\Lambda$

With

$$
f(r)=1-\frac{2M}{r}-\frac{\Lambda r^2}{3},
\qquad
n(r)=\frac{f'}2=\frac{M}{r^2}-\frac{\Lambda r}{3},
$$

the $t\,r\,t\,r$ component is

$$
R^t{}_{rtr}
=-\partial_r\Gamma^t{}_{tr}
+\Gamma^t{}_{tr}\Gamma^r{}_{rr}
-\left(\Gamma^t{}_{tr}\right)^2
=-\frac{n'}f
=\frac{2M/r^3+\Lambda/3}{f}.
$$

The remaining independent components are:

| Component | Value |
| --- | --- |
| $R^t{}_{rtr}$ | $(2M/r^3+\Lambda/3)/f$ |
| $R^t{}_{\theta t\theta}=R^r{}_{\theta r\theta}$ | $\Lambda r^2/3-M/r$ |
| $R^t{}_{\varphi t\varphi}=R^r{}_{\varphi r\varphi}$ | $(\Lambda r^2/3-M/r)\sin^2\theta$ |
| $R^\theta{}_{\varphi\theta\varphi}$ | $(2M/r+\Lambda r^2/3)\sin^2\theta$ |

The angular Christoffel symbols carry no $M$ or $\Lambda$, so the
cosmological constant enters the angular components only through $1-f$.

Contracting the Riemann tensor gives

$$
\mathrm{Ric}_{\mu\nu}=\Lambda g_{\mu\nu},
\qquad
S=4\Lambda,
\qquad
G_{\mu\nu}=-\Lambda g_{\mu\nu}.
$$

The physically important point is the split between the trace and the Weyl
tensor. Since

$$
C_{titj}=R_{titj}+\frac{\Lambda}{3}g_{ij},
$$

the de Sitter contribution to the Riemann tensor is precisely the trace part
that the Weyl tensor removes. The frame electric part of $C$ is therefore

$$
\mathrm{diag}\left(0,-\frac{2M}{r^3},\frac{M}{r^3},\frac{M}{r^3}\right)
$$

for every $\Lambda$. A cosmological constant changes the Ricci tensor and the
volume, but not the free gravitational field.

Squaring the whole frame tensor gives the Kretschmann scalar

$$
K=\frac{48M^2}{r^6}+\frac{8\Lambda^2}{3}.
$$

The first term is Schwarzschild's Weyl square; the second is the trace
contribution. Thus $\Lambda$ survives in $K$ even though it cancels from the
electric Weyl eigenvalues. Figures 1 and 2 show the two effects.

![Frame eigenvalues of the Schwarzschild–de Sitter Riemann tensor against $r$, for $M=1$ and $\Lambda=0,0.05,0.1$.](figures/tidal-eigenvalues.svg)

**Figure 1.** Frame eigenvalues of the Riemann tensor of Schwarzschild–de Sitter against $r$, for $M=1$ and $\Lambda=0$ (blue), $0.05$ (orange) and $0.1$ (green). Solid curves are the angular eigenvalue $R_{t\theta t\theta}=M/r^3-\Lambda/3$; dashed curves the radial one, $R_{trtr}=-2M/r^3-\Lambda/3$; dotted lines mark $-\Lambda/3$. Raising $\Lambda$ shifts both families rigidly by $-\Lambda/3$ and leaves the splitting $R_{t\theta t\theta}-R_{trtr}=3M/r^3$ unchanged. That shift is the trace part, and exactly what the Weyl tensor removes: the Weyl eigenvalues stay on the $\Lambda=0$ curves while both Riemann eigenvalues tend to $-\Lambda/3$ at large $r$. Generated from the closed forms above.

![Kretschmann scalar of Schwarzschild and Schwarzschild–de Sitter against $r$, for $M=1$ and $\Lambda=0,0.05,0.1$.](figures/kretschmann.svg)

**Figure 2.** Kretschmann scalar $K=R_{\rho\sigma\mu\nu}R^{\rho\sigma\mu\nu}$ against $r$, for $M=1$ and $\Lambda=0$ (blue), $0.05$ (orange), $0.1$ (green). Because the Weyl part is $\Lambda$-independent, $K=48M^2/r^6+\tfrac83\Lambda^2$: each de Sitter curve is the Schwarzschild one lifted by the constant $(8/3)\Lambda^2$ (dotted), so instead of decaying to zero the curvature tends to $8\Lambda^2/3$. That lift is the trace part again — the same $\Lambda$ that cancels from the electric Weyl eigenvalues in Figure 1 survives in the full Riemann square. The dashed curve is the Weyl-only invariant $48M^2/r^6$; the GPU pass checks the sum for $\Lambda=0.1$ to $1.9\times10^{-7}$ relative. Generated from the closed forms above.

The metric-level statements hold where $r\neq0$, $f\neq0$ and
$\sin\theta\neq0$. For $\Lambda>0$, the middle condition excludes the roots
of $3r-6M-\Lambda r^3$.

### 4.6 Alternative theories

The alternative-theory part of the development treats sixteen alternatives, at
the depth each admits.
Several are taken to their field equations, not merely named:

* **Einstein–Cartan.** An affine connection with torsion, metric compatibility,
  the contorsion tensor, and the algebraic inversion of Cartan's spin–torsion
  equation. In vacuum the torsion equation forces the GR reduction.
* **Teleparallel / TEGR.** The Weitzenböck connection and torsion from a tetrad,
  the superpotential and torsion scalar, a flat FLRW tetrad, the identity
  $R_{\mathrm{LC}}=-T+B$, and the $f(T)$ Friedmann equation.
* **Kaluza–Klein.** The five-dimensional metric with an explicit inverse, its
  unitriangular factorization, the compact-circle diffeomorphism inducing the
  $U(1)$ shift, the Kaluza miracle $R^5=R^4-\tfrac14F^2$, and the
  equivalence of the five-dimensional vacuum equations with four-dimensional
  Einstein–Maxwell.
* **Lovelock / Gauss–Bonnet.** Generalized Kronecker deltas, the five-index
  contraction identity, and the Bach–Lanczos theorem that the Gauss–Bonnet
  variation vanishes identically for $n\le4$.
* **Einstein–Aether.** The Jacobson–Mattingly coupling combinations, the
  kinetic tensor and quadratic Lagrangian, the spin-2/1/0 squared speeds, the
  GW170817 luminal-graviton condition, and the renormalized Newton constant.
* **Massive gravity.** The Fierz–Pauli mass term, the Boulware–Deser ghost-free
  tuning, the trace identities, the vDVZ static and light-deflection ratios,
  and the dRGT elementary-symmetric potentials.
* **PPN.** The full Will–Nordtvedt ten-parameter structure, the
  fully/semiconservative classes, embeddings of GR, Brans–Dicke, metric
  $f(R)$ and Nordström, and the light-deflection, Shapiro, perihelion and
  Nordtvedt factors.
* **Brans–Dicke and $f(R)$/Starobinsky.** The PPN parameter, coupling bounds
  and Cassini constraint, the $\omega\to\infty$ limit and ghost pole; the
  algebraic $f(R)$ field equation, its trace identity, the Starobinsky
  potential, scalar mass and Einstein-frame plateau.
* **Chameleon screening.** The density–mass–range chain, Yukawa suppression,
  the thin-shell factor, and the exterior profile with screened and unscreened
  fifth-force bounds.
* **MOND, MOG, TeVeS, Nordström.** The deep-MOND relation and flat rotation
  curves, the bounded MOG enhancement, the TeVeS disformal metric with explicit
  inverse and preserved Lorentzian signature, and Nordström's conformal metric
  with $S=-6\Box\phi/\phi^3$ and the Einstein–Fokker equivalence.
* **Galileon and Ostrogradsky.** The one-dimensional total-derivative and shift
  structure; the degenerate velocity Hessian and the Hamiltonian unbounded
  below, contrasted with a positive-definite kinetic term.

The depth is uneven and is stated per module. Einstein–Cartan, teleparallel,
Kaluza–Klein, Lovelock, Einstein–Aether, massive gravity, PPN, Brans–Dicke/$f(R)$
and chameleon screening carry their field equations or exact reductions; MOND,
MOG and TeVeS remain structural (their full cosmological perturbation theory is
not formalised), and the Galileon result is one-dimensional. None of these is a
full non-linear solution theory, and empirical strengths and weaknesses are
recorded in prose, not as theorems.

MOND, MOG and TeVeS are the subject of a fourth paper, which promotes them from
these structural statements to full field theories — action, field equations,
PPN limit, stability and cosmology — or records why a given alternative cannot
be promoted.

### 4.7 Conservation

The contracted Bianchi identity

$$
\nabla^\mu G_{\mu\nu}=0
$$

is proved for the Schwarzschild–de Sitter frame Einstein space, rather than
assumed. Because $\mathrm{Ric}=\Lambda\eta$ and $S=4\Lambda$ are constant,
the frame derivatives vanish and the identity reduces to
$\nabla^a\mathrm{Ric}_{ab}=\tfrac12\nabla_b S$; the divergence of the Einstein
tensor then follows. This is the conservation law that makes the field
equations consistent with the contracted Bianchi identity.

For a general curvature bundle the algebraic lemmas still take the identity as
an explicit parameter, because no covariant derivative for an arbitrary bundle
is formalised. That is a generality gap in the API, not an assumption in the
solution theory: no solution-theory theorem depends on it as a hypothesis. Once
the identity is supplied, $\alpha\,\mathrm{Ric}+\beta\,Sg$ is conserved only
when $\alpha=-2\beta$.

### 4.8 Kerr, Reissner–Nordström, FLRW, and linearized gravity

**Kerr.** In Boyer–Lindquist coordinates $(t,r,\theta,\varphi)$, with
$\Sigma=r^2+a^2\cos^2\theta$ and $\Delta=r^2-2Mr+a^2$, the metric is
stationary and axisymmetric. The development computes its Christoffel symbols
and proves

$$
\mathrm{Ric}_{\mu\nu}=0,\qquad S=0,\qquad G_{\mu\nu}=0
$$

at every point with $\Sigma\neq0$, $\Delta\neq0$ and $\sin\theta\neq0$.
It also proves the horizon structure $r_\pm=M\pm\sqrt{M^2-a^2}$, the extremal
coalescence at $a^2=M^2$, the stationary-limit surface, and the ZAMO
frame-dragging angular velocity. At $a=0$ the solution reduces to
Schwarzschild.

**Reissner–Nordström.** With

$$
f(r)=1-\frac{2M}{r}+\frac{Q^2}{r^2}
$$

and the radial Coulomb field $F_{01}=-Q/r^2$, the Maxwell stress-energy
satisfies

$$
G_{\mu\nu}=8\pi T^{\mathrm{EM}}_{\mu\nu}.
$$

The Ricci scalar vanishes and the electromagnetic stress-energy is trace free.
The inner and outer horizons, their coalescence at $Q^2=M^2$, and positivity
of $f$ in the overcharged regime follow from the same metric.

**FLRW.** For the homogeneous and isotropic metric with scale factor $a(t)$
and spatial curvature $k$,

$$
ds^2=-dt^2+a(t)^2
\left(\frac{dr^2}{1-kr^2}+r^2d\Omega^2\right),
$$

the coordinate pipeline gives the Ricci tensor, scalar curvature and Einstein
tensor. The Einstein equations hold exactly when the Friedmann equations do,
and the result is bridged to the cosmological FLRW API. Because that
equivalence is stated for general $k$, the initial-value side carries the same
curvature: the reduced evolution equation $2aa''+(a')^2+k=\Lambda a^2$ together
with the initial constraint $3(a')^2+3k=\Lambda a^2$ propagates the constraint
and yields the full field equations, so an expanding curved universe is
developed from data exactly as a flat one is.

**Linearized gravity.** Around $g=\eta+h$, the trace-reversed perturbation is
$\bar h_{\mu\nu}=h_{\mu\nu}-\tfrac12\eta_{\mu\nu}h$. The linearized Riemann,
Ricci and Einstein tensors are invariant under linearized diffeomorphisms, and
in Lorenz gauge

$$
G^{\mathrm{lin}}_{\mu\nu}
=-\frac12\Box_\eta\bar h_{\mu\nu}.
$$

The transverse–traceless plane wave solves the linearized vacuum equations, and
the Newtonian limit reduces to Poisson's equation
$\nabla^2\Phi=4\pi\rho$.

## 5. Numerical cross-check

The same metrics are evaluated independently by a Vulkan compute pass in double
precision. For each lattice point it computes $g_{ab}$, central-difference
derivatives, $\Gamma^k{}_{ij}$, $\partial_\mu\Gamma^k{}_{ij}$,
$R^\rho{}_{\sigma\mu\nu}$, $\mathrm{Ric}$, $R$, $G$, the Kretschmann
scalar, the frame electric part and four Riemann components. It also reads off
the extrinsic curvature of the coordinate-time slices with unit lapse and zero
shift, $K_{ij}=-\tfrac12\partial_t g_{ij}$, so that the initial-data
quantities can be checked in the same pass. The host compares the emitted
values with the closed forms.

Measured on an AMD RX 570 (RADV POLARIS10, Vulkan 1.4.354), 108 lattice points,
$h=10^{-4}$, tolerance $10^{-6}$ ($10^{-5}$ for Kerr, FLRW and the
interior sphere):

| Case / quantity | measured |
| --- | --- |
| Minkowski, $\max|Ric|$ | $0$ |
| Schwarzschild, $\max|Ric|$ | $1.831\times10^{-7}$ |
| Schwarzschild, Kretschmann vs $48M^2/r^6$ (relative) | $1.105\times10^{-7}$ |
| Schwarzschild–de Sitter $\Lambda=0.1$, $\max|Ric-\Lambda g|$ | $6.944\times10^{-7}$ |
| Schwarzschild–de Sitter, $K$ vs $48M^2/r^6+\tfrac83\Lambda^2$ (relative) | $1.910\times10^{-7}$ |
| Schwarzschild–de Sitter, $R^t{}_{rtr}$ | $5.923\times10^{-7}$ |
| Schwarzschild–de Sitter, Weyl electric part | $1.394\times10^{-8}$ |
| Kerr $a=0.5$, $\max|Ric|$ | $2.100\times10^{-7}$ |
| Kerr $a=0.5$, Kretschmann vs the closed form (relative) | $1.707\times10^{-7}$ |
| Kerr $a=0.5$, $\max|\nabla_a G^{ab}|$ (contracted Bianchi) | $5.044\times10^{-9}$ |
| Kerr $a=0.5$, $\max|G|$ | $1.416\times10^{-7}$ |
| Reissner–Nordström $Q=0.5$, $\max|G-8\pi T|$ | $1.085\times10^{-7}$ |
| Reissner–Nordström $Q=0.5$, $\max|R|$ | $2.405\times10^{-8}$ |
| Reissner–Nordström $Q=0.5$, Kretschmann vs the closed form (relative) | $1.173\times10^{-7}$ |
| Reissner–Nordström $Q=0.5$, $\max|\nabla_a G^{ab}|$ with $G\neq0$ | $6.827\times10^{-5}$ |
| Schwarzschild $M=2$ ($r\in[5,5.75]$), $\max|Ric|$ | $1.932\times10^{-7}$ |
| Schwarzschild–de Sitter $\Lambda=-0.05$, $\max|Ric-\Lambda g|$ | $1.833\times10^{-7}$ |
| Schwarzschild–de Sitter $\Lambda=-0.05$, Kretschmann vs the closed form (relative) | $7.513\times10^{-8}$ |
| FLRW $a=1+Ht+t^2$, $k=0.3$, $\max$ deviation of $Ric$, $R$, $G$ from the closed forms | $1.273\times10^{-6}$ |
| Interior Schwarzschild $Rc=5$, $Ra=4$, $\max|G-8\pi\,\mathrm{diag}(\rho,p,p,p)|$ | $8.895\times10^{-8}$ |
| Flat expanding slicing $a=1+Ht+t^2$ (Cartesian), $\max|K_{ij}+aa'\delta_{ij}|$, $|\operatorname{tr}K+3a'/a|$, $|(\operatorname{tr}K)^2-K_{ij}K^{ij}-6(a'/a)^2|$ | $1.263\times10^{-7}$ |
| Curved expanding slicing $k=0.3$, $\max|K_{ij}+(a'/a)h_{ij}|$, $|\operatorname{tr}K+3a'/a|$, $|(\operatorname{tr}K)^2-K_{ij}K^{ij}-6(a'/a)^2|$, $|2G_{tt}-{}^{3}R-(\operatorname{tr}K)^2+K_{ij}K^{ij}|$ | $9.399\times10^{-7}$ |
| Vacuum Milne slicing $a=1+t$, $k=-1$, $\max|\mathrm{Ric}|$, $|G|$, and the same ADM checks | $9.993\times10^{-7}$ |
| Anisotropic Kasner slicing $a_i=(1+t)^{p_i}$, $p=(-1/3,2/3,2/3)$, $\max|\mathrm{Ric}|$, $|G|$, and the anisotropic ADM checks | $1.658\times10^{-8}$ |
| Kasner flow, $\max|\partial_t h_{ij}+2K_{ij}|$, $|\partial_t K^i{}_j-(\operatorname{tr}K)K^i{}_j|$ | $2.223\times10^{-9}$ |
| Conformally flat planar slice $h_{ij}=(1+x)^4\delta_{ij}$, $\max|G_{ij}-\mathrm{diag}(0,4,-2,-2)/(1+x)^2|$ and $|2G_{tt}-{}^{3}R|$ | $8.000\times10^{-8}$ |

The de Sitter case is the control: it has genuinely nonzero Ricci curvature,
recovered at the same noise level as the vacuum case, so the vacuum test is not
vacuous. FLRW and the interior sphere are further non-vacuum controls: FLRW
exercises the expansion terms, and the interior sphere checks the
constant-density Einstein tensor. The host also forms the frame components
$R_{ab}/\sqrt{|g_{aa}g_{bb}|}$ and checks them against
$\Lambda\,\mathrm{diag}(-1,1,1,1)$, which lands at $2.0\times10^{-8}$ for
both static cases. It confirms the lifted Kretschmann scalar of Figure 2 to
$1.9\times10^{-7}$ relative. The Kerr and Reissner–Nordström Kretschmann
checks contract the full Riemann tensor rather than only its trace, and the
static checks are repeated at $M=2$ and at negative $\Lambda$, so no
tolerance is tuned to a single parameter set.

The extrinsic-curvature row is the initial-value counterpart of the curvature
rows. On a flat expanding slicing with $a(t)=1+Ht+t^2$ the slices are flat, so
the Hamiltonian value is entirely kinetic, $(\operatorname{tr}K)^2-K_{ij}K^{ij}
=6(a'/a)^2=6H^2$, while the momentum constraint vanishes identically because
both the metric and the extrinsic curvature are spatially constant. The pass
recovers $K_{ij}=-aa'\delta_{ij}$, $\operatorname{tr}K=-3a'/a$ and the
Hamiltonian value at $1.3\times10^{-7}$, the same level as the static
curvature checks, so the constraint residual is difference-quotient noise
rather than a genuine violation. This row was measured on the software driver,
which reproduces the static numbers to the same accuracy.

Curvature changes only the last term. On a spatially curved slicing the metric
reads $h_{ij}=(a\psi)^2\delta_{ij}$ in isotropic coordinates, the extrinsic
curvature is still $K_{ij}=-(a'/a)h_{ij}$, and in mixed form
$K^i{}_j=-(a'/a)\delta^i{}_j$ is spatially constant, so the momentum constraint
still vanishes and the trace–square combination still reduces to $6(a'/a)^2$.
The slice's own ${}^{3}R=6k/a^2$ enters the full Hamiltonian value,
${}^{3}R+6(a'/a)^2$, and is derived rather than assumed: differentiating the
Christoffel symbols of $(a\psi)^2\delta_{ij}$ gives
$\mathrm{Ric}_{ij}=(2k/s^2)\delta_{ij}$ with $s=1+k|x|^2/4$, hence
${}^{3}R=6k/a^2$ on the slice. With $3((a')^2+k)=\Lambda a^2$ the constraint
value is $2\Lambda$. The vacuum Milne slicing $(a=1+t, k=-1)$ is the exact
curved solution: its Einstein tensor vanishes, and the same pass confirms that
the extrinsic curvature and the constraint relation hold there too, so the
curved recovery is checked on a case whose field equations are genuinely zero
rather than on a non-vacuum control alone.

Anisotropic data are the next step away from symmetry. On the flat slice the
diagonal extrinsic curvature $K_{ij}=-p_i\delta_{ij}$ solves both constraints
exactly when $\sum p_i=\sum p_i^2=1$, and the diagonal Bianchi I metric
$a_i(t)=(1+t)^{p_i}$ is the exact vacuum Kasner development. The pass evaluates
the fractional powers by a double-precision Newton iteration, because the
single-precision power of the shader language is amplified by the second
differences, and then confirms the extrinsic curvature, its trace, the kinetic
combination and the vanishing Hamiltonian value to $1.7\times10^{-8}$. The same
pass differentiates the closed-form scale factors and compares them with the
computed extrinsic curvature, so the development is checked as a family and not
only slice by slice: $\partial_t h_{ij}=-2K_{ij}$ and
$\partial_tK^i{}_j=(\operatorname{tr}K)K^i{}_j$ hold to $2.2\times10^{-9}$, and
the shear identity $K_{ij}K^{ij}=(\operatorname{tr}K)^2=1/(1+t)^2$ is recovered
to the same order. These
data are homogeneous but not isotropic, so rotational symmetry is no longer
what carries the development. The pass checks the tensor, its trace, the kinetic
combination and the relation $2G_{tt}={}^{3}R+(\operatorname{tr}K)^2
-K_{ij}K^{ij}$ on the $k=0.3$ slicing to $9.4\times10^{-7}$, so the curvature
term is confirmed against the independently computed Einstein tensor rather
than entered by hand.

Homogeneity of the constraint layer is dropped by the conformally flat planar
slice, whose spatial metric is $h_{ij}=(1+x)^4\delta_{ij}$. Its Christoffel
symbols, its Ricci tensor $\mathrm{diag}(4,-2,-2)/s^2$ and its vanishing scalar
curvature are derived rather than assumed; with vanishing extrinsic curvature
the momentum constraint is trivial and the Hamiltonian value is exactly
${}^{3}R=0$, so these are vacuum constraint data at a moment of time symmetry
whose spatial geometry is neither flat nor homogeneous. The pass confirms the
Einstein tensor $\mathrm{diag}(0,4,-2,-2)/s^2$ to $8.0\times10^{-8}$ and the
vanishing scalar curvature to $1.5\times10^{-7}$; the curvature is of order
one, so this check cannot be passed by a flat slice.

![Maximum deviations of every computed quantity from its closed form, on a logarithmic scale.](figures/numerical-checks.svg)

**Figure 3.** Every residual reported by the pass, one bar per check, on a common logarithmic scale, with the tolerance admitted for that check marked by a dashed tick. Each bar is a maximum over the lattice. The expanding flat slicing and the two flat-curvature slicings sit at the same noise level as the static metrics, so the extrinsic curvature and the Hamiltonian value are recovered as accurately as the curvature itself; the vanishing residuals in the flat case are exact, since that metric is constant. A non-vacuum check such as the expanding slicing matters because it would be insensitive to an error that only shows up in the expansion terms. Generated directly from the output of the pass.

This is a regression test for the implementation and for the closed forms, not
evidence for the theorems. Finite differences say nothing about an analytic
solution; the symbolic statement is exact, while the numerical agreement is
second-order accurate at $h^2\approx10^{-8}$ with roundoff
$\varepsilon/h^2\approx10^{-8}$.

## 6. Limitations

The frame-level Weyl, Kretschmann, Ricci and Einstein results are total. The
metric-level derivations in Schwarzschild coordinates assume $r\neq0$,
$f\neq0$ and $\sin\theta\neq0$. These are coordinate restrictions, not
physical ones. At $r=0$ the curvature scalar diverges, so no chart can remove
that point. At $f=0$ the static chart's $g_{rr}$ and $g^{rr}$ diverge,
although the curvature is finite; this is the horizon. At $\sin\theta=0$ the
angular coordinate $\varphi$ degenerates, as it does on any polar axis.

The ingoing Eddington–Finkelstein chart removes the $f\neq0$ obstruction at
the level of the metric and inverse: the metric is a nondegenerate tensor at
$r=2M$, with $g_{rr}=0$, $g^{rr}=0$ and $g_{vr}=1$. Its coordinate Ricci
tensor is proved flat directly from the EF components, including at $r=2M$.
It does not remove the curvature singularity or the axis, and the full Riemann
component theorems above remain stated in Schwarzschild coordinates. A Kruskal–Szekeres chart is now available at metric level, with a certified
nondegenerate metric across the horizon. The Eddington–Finkelstein and
Schwarzschild exterior charts are proved to agree on their overlap, via the
tortoise-coordinate transition map and a metric pullback identity; general
multi-chart gluing still requires the Cauchy development treated in the
companion paper.

## 7. Reproducibility

Every derivation in this paper is machine-checked: each claim follows from its
hypotheses, and the logical basis is that of the standard foundations of
mathematics. The implementation, its audit and the status of each statement are
maintained with the source, so a reader who wants to repeat the checks can do
so; the engineering details are not part of the exposition.

The numerical pass evaluates the same tensor components in double precision and
reproduces the closed forms at the stated accuracy, including the extrinsic
curvature of a family of expanding spatial slices and the constraint
combination it enters. It checks quantities that are themselves theorems, so it
tests the implementation against the mathematics rather than substituting for
it.

## 8. Conclusion

The solution theory of general relativity is formalisable, at least for the
static spherically symmetric family and several further exact solutions. The
Schwarzschild–de Sitter calculation shows why this matters: the cosmological
constant appears in every Riemann component, yet cancels from the Weyl tensor.
A formalisation turns that cancellation into a theorem rather than a remark.
The same chain $g\mapsto\partial g\mapsto\Gamma\mapsto\partial\Gamma\mapsto
R\mapsto\mathrm{Ric}\mapsto S\mapsto G$ now runs from the line element to the
field equation for Schwarzschild, Schwarzschild–de Sitter, Kerr,
Reissner–Nordström and FLRW. The horizon-regular Eddington–Finkelstein metric
removes the first coordinate obstruction, and its coordinate Ricci tensor is
proved flat directly, including at the horizon. What remains is the global
initial-value problem: the existence and uniqueness of a maximal development
for arbitrary constraint-satisfying data.

## References

1. J. Tooby-Smith. *HepLean.* arXiv:2405.08863.
2. QIQT. *An audited human–AI loop: a conditional derivation of the Einstein field equations.* Zenodo 20837810.
3. `TataSatyaPratheek/mathematical-physics-lean`. https://github.com/TataSatyaPratheek/mathematical-physics-lean
4. `anthropics/formal-math`, `anthropics/fermats-last-theorem`, `openai/ten-proofs`, `openai/math`.
5. R. M. Wald. *General Relativity.* University of Chicago Press, 1984.
6. C. W. Misner, K. S. Thorne, J. A. Wheeler. *Gravitation.* Freeman, 1973.
7. Y. Choquet-Bruhat, R. Geroch. *Global aspects of the Cauchy problem in general relativity.* Comm. Math. Phys. 14 (1969) 329–335.
8. M. Milgrom. *A modification of the Newtonian dynamics as a possible alternative to the hidden mass hypothesis.* ApJ 270 (1983) 365.
9. J. W. Moffat. *Scalar–tensor–vector gravity theory.* JCAP 03 (2006) 004.
10. J. D. Bekenstein. *Relativistic gravitation theory for the modified Newtonian dynamics paradigm.* Phys. Rev. D 70 (2004) 083509.
11. M. Ostrogradsky. *Mémoires sur les équations différentielles, relatives au problème des isopérimètres.* Mem. Acad. St. Petersbourg 6 (1850) 385.
12. A. Vergara Gil. *The Cauchy Problem for the Einstein Equations: Formalised Constraints, a Wave Model, and a Roadmap.* Companion manuscript, 2026.
13. Y. Choquet-Bruhat. *Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires.* Acta Math. 88 (1952) 141–225. doi:10.1007/BF02392131. No arXiv version.
14. Y. Choquet-Bruhat. *Beginnings of the Cauchy problem.* arXiv:1410.3490 (2014).
15. Y. Choquet-Bruhat. *General Relativity and the Einstein Equations.* Oxford Mathematical Monographs, Oxford University Press, 2009.
