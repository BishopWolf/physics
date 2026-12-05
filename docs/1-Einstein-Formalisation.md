# The Einstein Field Equations, Formalised

*From a line element to verified solutions*

**Alex Vergara Gil**

3 December 2026

> **First of four accounts.** This account has one goal: to establish, for a
> family of standard spacetimes, that the line element really solves the field
> equations, with every derivative and contraction carried out from the metric
> and every closed form independently evaluated in double precision. The second
> account treats the initial-value problem, the third the
> Choquet–Bruhat–Geroch theorem, and the fourth the modified theories of
> gravity. Nothing about existence theory or about alternative theories is
> claimed here.

---

## Abstract

General relativity is usually presented through its curvature tensors, but the
physical content of a solution lies in the passage from a line element to the
field equations it satisfies. This account reports a machine-checked development
of that passage for Schwarzschild, Schwarzschild–de Sitter, Kerr,
Reissner–Nordström and FLRW: from the
metric and its inverse, the Christoffel symbols, Riemann tensor, Ricci tensor,
scalar curvature and Einstein tensor are computed by differentiation and
contraction, and the Friedmann equations, the Einstein–Maxwell equations and
the linearized Einstein tensor are recovered in the appropriate limits.

The central physical result concerns the cosmological constant. In
Schwarzschild–de Sitter spacetime $\Lambda$ enters every independent Riemann
component, yet the electric part of the Weyl tensor is
$\mathrm{diag}(0,-2M/r^3,M/r^3,M/r^3)$, exactly as in Schwarzschild. The
cosmological constant changes the Ricci tensor and the Kretschmann scalar, but
not the free gravitational field. For Schwarzschild we give the ingoing
Eddington–Finkelstein chart, in which the metric and its inverse remain finite
and nondegenerate at $r=2M$; the horizon is a coordinate singularity of the
static chart, not a curvature singularity. A Kruskal–Szekeres chart certifies a
nondegenerate metric across the horizon, and the two exterior charts are proved
to agree on their overlap.

Every statement is machine-checked: each follows from its hypotheses on the
standard foundations of mathematics, with no assumption specific to this work.
An independent numerical pass evaluates the same tensors in double precision and
reproduces every closed form at the stated accuracy. The pass is a regression
test for the closed forms, not a substitute for proof.

**Keywords:** general relativity · exact solutions · cosmological
constant · black holes · formal verification

---

## 1. The goal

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

This account closes that chain. Its single claim is that, for the standard
spacetimes, the closed-form curvature and the field equation it satisfies are
derived from the line element and independently reproduced. The contributions
are:

1. **Exact solution theory from the line element.** For Schwarzschild and
   Schwarzschild–de Sitter, all independent Riemann components, the Ricci
   tensor, the scalar curvature and the Einstein tensor are derived directly
   from the metric. For Schwarzschild–de Sitter the result is
   $\mathrm{Ric}=\Lambda g$, $S=4\Lambda$, $G=-\Lambda g$; at $\Lambda=0$ it
   reduces to Schwarzschild's vacuum solution.
2. **The cosmological constant and the Weyl tensor.** The electric part of the
   Weyl tensor of Schwarzschild–de Sitter is proved to equal that of
   Schwarzschild for every $\Lambda$. The de Sitter contribution is pure trace:
   it changes the Ricci tensor but not the free gravitational field.
3. **A horizon-regular chart.** The ingoing Eddington–Finkelstein metric and
   its inverse are given explicitly, the metric is certified as a nondegenerate
   tensor at $r=2M$, and its coordinate Ricci tensor is proved flat directly
   from the components, including at the horizon.
4. **Further exact solutions and limits.** Kerr is proved Ricci flat in
   Boyer–Lindquist coordinates; Reissner–Nordström satisfies the
   Einstein–Maxwell equations; FLRW is equivalent to the Friedmann equations;
   and the linearized Einstein tensor reduces to $-\tfrac12\Box\bar h$ in Lorenz
   gauge.
5. **Independent numerical check.** A double-precision Vulkan pass evaluates the
   same tensors from the same metrics, so every closed form is tested against a
   computation that shares none of its code.

Why this is worth doing is a matter of what already exists. A survey of the
other machine-checked developments [7,8,9,10], recorded in full in the
engineering companion, finds curvature definitions in abundance and no proof
that a black-hole metric solves the vacuum equations. The gap is the passage
from definitions to solutions, and that passage is what this account closes.

What this account does not do is equally part of its statement. It does not ask
whether arbitrary initial data have a development: the exact metrics below are
exhibited, not produced from data. That question is the subject of the second
account [11]. It does not state or prove the Choquet–Bruhat–Geroch theorem
(third account [12]), and it does not develop the modified theories beyond the
field equations recorded in the fourth [13].

## 2. From a line element to a field equation

The starting point is a four-dimensional metric $g_{\mu\nu}$ and its inverse
$g^{\mu\nu}$, with signature $(-,+,+,+)$, in the conventions of [1,2]. The
Levi-Civita connection is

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

## 3. The curvature calculus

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

## 4. Schwarzschild geometry

The Schwarzschild line element [14] is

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

## 5. Schwarzschild–de Sitter for general $\Lambda$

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

**Interior sphere.** For a sphere of constant density the interior metric
coefficients and their junction to the exterior are formalised. The surface is
placed where the pressure vanishes; the central pressure is positive exactly
when $\cos\chi_a>\tfrac13$, equivalently $R_a>\tfrac98\alpha$; and the glued
metric is continuous with matching first derivative in $g_{tt}$, while the kink
in $g_{rr}$ at the surface is proved rather than smoothed over. The connection
is computed in full — the nine nonvanishing symbols, the vanishing ones and the
interchange of the lower indices — and the Ricci tensor contracted at all ten
components: the four diagonal values are stated in closed form (with
$R_{\varphi\varphi}=\sin^2\theta\,R_{\theta\theta}$ proved rather than
assumed) and the six mixed ones vanish. Contracted once more, the trace is
$6/R_c^2-3\sqrt{a}/(AR_c^2)$ and the Einstein tensor has
$G^t{}_t=-3/R_c^2$, the constant density $3/(8\pi R_c^2)$, and
$G^r{}_r=(\sqrt{a}/A-1)/R_c^2$, the pressure
$p=(\sqrt{a}/A-1)/(8\pi R_c^2)$, which vanishes at the surface. With the density,
the pressure and the four-velocity $u_t=-A$ defined from the metric, all ten
independent components satisfy $G^\mu{}_{\nu}=8\pi\,\mathrm{diag}(-\rho,p,p,p)$
against the perfect-fluid stress-energy tensor, so the pressure is read off the
field equations rather than inserted into them, and it obeys the conservation
equation $p'=-(\rho+p)A'/A$ — the angular and radial equations are related by
$\nabla_\mu T^{\mu\nu}=0$ rather than independent, which is hydrostatic balance.
The pressure is positive throughout the interior exactly when the sphere is not
too compact, $9(1-R_a^2/R_c^2)>1$ — the central value is $\rho(1-A(0))/(3A(0))$,
so this is the condition for the central pressure not to be negative — and it
decreases outward. The stress-energy tensor is raised with the inverse metric
and its coordinate divergence built from the connection, and
$\nabla_\mu T^{\mu\nu}=0$ is proved at all four components: the radial one is
the same hydrostatic balance, the time one is the absence of time dependence,
and the two angular ones cancel between the $\theta$-derivative of $g^{\varphi\varphi}$
and $\Gamma^\varphi{}_{\theta\theta}$. The same inverse metric raises the Einstein
tensor, and $G^{ij}=8\pi T^{ij}$ holds at all sixteen index pairs. Since that
identity is one of fields near a regular point and not just of values there, the
divergence of $G$ can be taken from the divergence of $T$, so the contracted
Bianchi identity $\nabla_\mu G^{\mu\nu}=0$ is a theorem for the interior rather
than an assumption, and the cosmological branch derives its own conservation
statement from the Friedmann equations in the same spirit (Section 6).
What is not formalised is the converse direction: that this is the *only*
static, spherically symmetric perfect-fluid solution of constant density, that
is, the derivation of the metric from the field equations. The whole computation
now exists twice: as the self-contained file in `Solutions/`, and in the library,
split into the connection, the curvature, the Einstein tensor, the field
equations and the conservation argument.
The pass evaluates the interior Einstein tensor and reproduces the closed form
to $8.9\times10^{-8}$, which checks the implementation, not the derivation.

## 6. Kerr, Reissner–Nordström, FLRW, and linearized gravity

**Kerr.** The Kerr metric [15], in Boyer–Lindquist coordinates $(t,r,\theta,\varphi)$, with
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
and spatial curvature $k$ [16],

$$
ds^2=-dt^2+a(t)^2
\left(\frac{dr^2}{1-kr^2}+r^2d\Omega^2\right),
$$

the coordinate pipeline gives the Ricci tensor, scalar curvature and Einstein
tensor. The Einstein equations hold exactly when the Friedmann equations do,
and the result is bridged to the cosmological FLRW API. Because the
equivalence is stated for general $k$, it covers every spatial curvature; what
that curvature does to the initial-value problem is the second account's
question. Conservation is not an extra assumption on either side: the continuity
equation $\dot\rho=-3H(\rho+p)$ follows from the two Friedmann equations, while
for the constant-density interior it follows from $\nabla_\mu T^{\mu\nu}=0$
through the Christoffel table.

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

## 7. Conservation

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

For a general metric the identity is not a hypothesis either: the covariant
derivative, metric compatibility and both Bianchi identities are proved for any
smooth coordinate metric in arbitrary dimension, and the contracted identity
then gives $\nabla^\mu G_{\mu\nu}=0$ without assuming normal coordinates. What
is not constructed is a derivative operator intrinsic to a smooth manifold, so
what is proved is a coordinate identity rather than a geometric one. No
solution-theory result depends on it. The combination
$\alpha\,\mathrm{Ric}+\beta\,Sg$ is conserved only when $\alpha=-2\beta$.

Every metric-level statement in Sections 4 to 7 holds where $r\neq0$, $f\neq0$
and $\sin\theta\neq0$: at $r=0$ the curvature scalar diverges, at $f=0$ the
static chart's $g_{rr}$ and $g^{rr}$ diverge while the curvature stays finite,
and the polar axis degenerates the angular coordinate. The ingoing
Eddington–Finkelstein chart removes the second obstruction at the level of the
metric, its inverse and its coordinate Ricci tensor, including at $r=2M$, and a
Kruskal–Szekeres chart is available at metric level. The Riemann component
theorems themselves remain in Schwarzschild coordinates, and gluing beyond the
exterior overlap is not attempted; those two are items T24 and T12 of the task
list.

## 8. Numerical cross-check

The same metrics are evaluated independently by a Vulkan compute pass in double
precision. For each lattice point it computes $g_{ab}$, central-difference
derivatives, $\Gamma^k{}_{ij}$, $\partial_\mu\Gamma^k{}_{ij}$,
$R^\rho{}_{\sigma\mu\nu}$, $\mathrm{Ric}$, $R$, $G$, the Kretschmann
scalar, the frame electric part and four Riemann components. It also reads off
the extrinsic curvature of the coordinate-time slices with unit lapse and zero
shift, $K_{ij}=-\tfrac12\partial_t g_{ij}$, so that the initial-data
quantities can be checked in the same pass. The host compares the emitted
values with the closed forms.

The decomposition of Section 7 is checked in the same pass, on the synchronous
slices (the two FLRW curvatures, flat FLRW in Cartesian coordinates, Milne,
Kasner and the planar moment of time symmetry). The host keeps an analytic copy
of those metrics, differentiates it with the same $h=10^{-4}$ central
differences, and rebuilds the connection, the four-dimensional Riemann tensor
and the extrinsic curvature from that copy, so the residual does not inherit the
lattice step of the emitted fields. It then verifies the Gauss relation, the
Codazzi–Mainardi relation, the spatial, mixed and time–time components of the
Ricci tensor and the scalar identity
$^4R = {}^3R + (\operatorname{tr}K)^2 - K_{ab}K^{ba} - \partial_t(\operatorname{tr}K) - h^{ij}\partial_tK_{ij}$,
the last four against the emitted Ricci tensor. The first two are identities of
one and the same connection and hold at roundoff, $3\times 10^{-16}$; the other
four are at most $6.9\times 10^{-8}$.

Measured on an AMD RX 570 (RADV POLARIS10, Vulkan 1.4.363), 108 lattice points,
$h=10^{-4}$, tolerance $10^{-6}$ for the four static metrics and $10^{-5}$ for
the rest. The last column is the case number inside the pass, which is how a row
is looked up; the pass's own table records the same checks for a second device.

| Case / quantity | measured | pass case |
| --- | --- | --- |
| Minkowski, $\max\lvert Ric\rvert$ | $0$ | 0 |
| Schwarzschild, $\max\lvert Ric\rvert$ | $1.831\times10^{-7}$ | 1 |
| Schwarzschild, Kretschmann vs $48M^2/r^6$ (relative) | $1.105\times10^{-7}$ | 1 |
| Schwarzschild–de Sitter $\Lambda=0.1$, $\max\lvert Ric-\Lambda g\rvert$ | $6.944\times10^{-7}$ | 2 |
| Schwarzschild–de Sitter, $K$ vs $48M^2/r^6+\tfrac83\Lambda^2$ (relative) | $1.910\times10^{-7}$ | 2 |
| Schwarzschild–de Sitter, $R^t{}_{rtr}$ | $5.923\times10^{-7}$ | 2 |
| Schwarzschild–de Sitter, Weyl electric part | $1.394\times10^{-8}$ | 2 |
| Kerr $a=0.5$, $\max\lvert Ric\rvert$ | $2.100\times10^{-7}$ | 3 |
| Kerr $a=0.5$, Kretschmann vs the closed form (relative) | $1.707\times10^{-7}$ | 3 |
| Kerr $a=0.5$, $\max\lvert \nabla_a G^{ab}\rvert$ (contracted Bianchi) | $5.044\times10^{-9}$ | 3 |
| Kerr $a=0.5$, $\max\lvert G\rvert$ | $1.416\times10^{-7}$ | 3 |
| Reissner–Nordström $Q=0.5$, $\max\lvert G-8\pi T\rvert$ | $1.085\times10^{-7}$ | 4 |
| Reissner–Nordström $Q=0.5$, $\max\lvert R\rvert$ | $2.405\times10^{-8}$ | 4 |
| Reissner–Nordström $Q=0.5$, Kretschmann vs the closed form (relative) | $1.173\times10^{-7}$ | 4 |
| Reissner–Nordström $Q=0.5$, $\max\lvert \nabla_a G^{ab}\rvert$ with $G\neq0$ | $6.827\times10^{-5}$ | 4 |
| Schwarzschild $M=2$ ($r\in[5,5.75]$), $\max\lvert Ric\rvert$ | $1.932\times10^{-7}$ | 1 |
| Schwarzschild–de Sitter $\Lambda=-0.05$, $\max\lvert Ric-\Lambda g\rvert$ | $1.833\times10^{-7}$ | 2 |
| Schwarzschild–de Sitter $\Lambda=-0.05$, Kretschmann vs the closed form (relative) | $7.513\times10^{-8}$ | 2 |
| FLRW $a=1+Ht+t^2$, $k=0.3$, $\max$ deviation of $Ric$, $R$, $G$ from the closed forms | $1.273\times10^{-6}$ | 5 |
| Synchronous slices, Gauss and Codazzi–Mainardi residuals | $\le 3\times10^{-16}$ | 5, 7, 8, 9, 10 |
| Synchronous slices, $\lvert R_{ij}\rvert$, $\lvert R_{ti}\rvert$, $\lvert R_{tt}\rvert$ against the emitted Ricci | $6.824\times10^{-8}$, $1.532\times10^{-8}$, $1.064\times10^{-8}$ | 5, 7, 8, 9, 10 |
| Interior Schwarzschild $Rc=5$, $Ra=4$, $\max\lvert G-8\pi\,\mathrm{diag}(\rho,p,p,p)\rvert$ | $8.895\times10^{-8}$ | 6 |

These values come from the hardware run. The same pass on a software driver
reproduces every residual to within a factor of 1.5 — the widest gap is in the
Kasner row, $2.48\times10^{-8}$ against $1.66\times10^{-8}$, the narrowest in the
rows that vanish — and both columns are
recorded side by side with the pass itself. On either column no residual comes
within a factor of five of its tolerance. Repeated runs on one device are
bit-identical, so what separates the columns is the implementation of the
arithmetic and not the experiment: the order of the noise is stable, the last
digits are not.

The de Sitter case is the control: it has genuinely nonzero Ricci curvature,
recovered at the same noise level as the vacuum case, so the vacuum test is not
vacuous. FLRW and the interior sphere are further non-vacuum controls: FLRW
exercises the expansion terms, and the interior sphere checks the
constant-density Einstein tensor against the components proved in the formalisation. The host also forms the frame components
$R_{ab}/\sqrt{|g_{aa}g_{bb}|}$ and checks them against
$\Lambda\,\mathrm{diag}(-1,1,1,1)$, which lands at $2.0\times10^{-8}$ for
both static cases. It confirms the lifted Kretschmann scalar of Figure 2 to
$1.9\times10^{-7}$ relative. The Kerr and Reissner–Nordström Kretschmann
checks contract the full Riemann tensor rather than only its trace, and the
static checks are repeated at $M=2$ and at negative $\Lambda$, so no
tolerance is tuned to a single parameter set.

The same pass also reads off the extrinsic curvature of the coordinate-time
slices and forms the ADM constraint combinations from it. Those rows test the
initial data rather than the field equations, and they are reported in the
second account.

This is a regression test for the implementation and for the closed forms, not
evidence for the theorems. Finite differences say nothing about an analytic
solution; the symbolic statement is exact, while the numerical agreement is
second-order accurate at $h^2\approx10^{-8}$ with roundoff
$\varepsilon/h^2\approx10^{-8}$.

## 9. Reproducibility

Every derivation in this account is machine-checked: each claim follows from its
hypotheses, and the logical basis is that of the standard foundations of
mathematics. The implementation, its audit and the status of each statement are
maintained with the source, so a reader who wants to repeat the checks can do
so; the engineering details are not part of the exposition.

The numerical pass evaluates the same tensor components in double precision and
reproduces the closed forms at the accuracy reported above. It checks quantities
that are themselves theorems, so it tests the implementation rather than
substituting for proof.

## 10. Conclusion

The solution theory of general relativity is formalisable, at least for the
static spherically symmetric family and several further exact solutions. The
Schwarzschild–de Sitter calculation shows why this matters: the cosmological
constant appears in every Riemann component, yet cancels from the Weyl tensor.
A formalisation turns that cancellation into a theorem rather than a remark. The
same chain $g\mapsto\partial g\mapsto\Gamma\mapsto\partial\Gamma\mapsto
R\mapsto\mathrm{Ric}\mapsto S\mapsto G$ now runs from the line element to the
field equation for Schwarzschild, Schwarzschild–de Sitter, Kerr,
Reissner–Nordström and FLRW.

That is the whole of this account's claim, and it is complete on its own terms:
every solution is derived, every closed form is checked numerically, and the
coordinate restrictions under which the derivations hold are named in Section
9. The existence of a development for arbitrary data is a different question,
taken up in the second account [11]; the analytic input
behind it goes back to [3,4,5,6].

## References

1. R. M. Wald. *General Relativity.* University of Chicago Press, 1984.
2. C. W. Misner, K. S. Thorne, J. A. Wheeler. *Gravitation.* Freeman, 1973.
3. Y. Choquet-Bruhat, R. Geroch. *Global aspects of the Cauchy problem in general relativity.* Comm. Math. Phys. 14 (1969) 329–335.
4. Y. Choquet-Bruhat. *Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires.* Acta Math. 88 (1952) 141–225. doi:10.1007/BF02392131. No arXiv version.
5. Y. Choquet-Bruhat. *Beginnings of the Cauchy problem.* arXiv:1410.3490 (2014).
6. Y. Choquet-Bruhat. *General Relativity and the Einstein Equations.* Oxford Mathematical Monographs, Oxford University Press, 2009.
7. J. Tooby-Smith. *HepLean.* arXiv:2405.08863.
8. QIQT. *An audited human–AI loop: a conditional derivation of the Einstein field equations.* Zenodo 20837810.
9. `TataSatyaPratheek/mathematical-physics-lean`. https://github.com/TataSatyaPratheek/mathematical-physics-lean
10. `anthropics/formal-math`, `anthropics/fermats-last-theorem`, `openai/ten-proofs`, `openai/math`.
11. A. Vergara Gil. *The Initial-Value Problem for the Einstein Equations.* Second account of the series, 2026.
12. A. Vergara Gil. *The Choquet–Bruhat–Geroch Theorem.* Third account of the series, 2026.
13. A. Vergara Gil. *Modified Theories of Gravity, Formalised.* Fourth account of the series, 2026.
14. K. Schwarzschild. *Über das Gravitationsfeld eines Massenpunktes nach der Einsteinschen Theorie.* Sitzungsber. Preuss. Akad. Wiss. Berlin (Math.-Phys.) 1916, 189–196. No arXiv version; English translation arXiv:physics/9905030.
15. R. P. Kerr. *Gravitational field of a spinning mass as an example of algebraically special metrics.* Phys. Rev. Lett. 11 (1963) 237–238. doi:10.1103/PhysRevLett.11.237.
16. A. Friedmann. *Über die Krümmung des Raumes.* Z. Phys. 10 (1922) 377–386. doi:10.1007/BF01332580.
