# The Cauchy Problem for the Einstein Equations: Formalised Constraints, a Wave Model, and a Roadmap

**Alex Vergara Gil**

24 November 2026

> **Companion paper.** This is the second of two accounts. Paper I
> (`Gravitation-Formalisation.md`) is the solution-theory paper: it proves that
> explicit metrics — Schwarzschild, Schwarzschild–de Sitter, Kerr,
> Reissner–Nordström, FLRW and the interior sphere — have the curvature and
> satisfy the field equations claimed for them. This paper isolates the other
> half of the subject: the initial-value problem. It records what is already
> established, states the Choquet–Bruhat–Geroch theorem precisely, and sets out
> the layers that are still missing. It does **not** claim a proof of that
> theorem.

---

## Abstract

The initial-value formulation of general relativity rests on two independent
layers: the ADM constraint equations on a Cauchy slice, and local
well-posedness of the evolution equations. This paper reports the first layer
as established in a machine-checked development — the Hamiltonian and momentum
constraints, their moment-of-time-symmetry and maximal-slicing reductions, flat
vacuum data, and a non-vacuum data set showing that the constraints are not
automatic — together with local existence and uniqueness for the geodesic Cauchy
problem via Picard–Lindelöf.

It then establishes a genuine PDE Cauchy theorem: the d'Alembert formula solves
the one-dimensional wave equation with prescribed initial position and
velocity, including the proof that $\partial_t^2u=\partial_x^2u$. This is a
linear model, not the Einstein equations. The energy method gives zero-data
uniqueness on a closed interval and, by applying it to the difference of two
solutions, general-data uniqueness under explicit regularity and boundary
hypotheses. A three-dimensional box version, including energy conservation and
uniqueness for the constant-coefficient wave equation, is also established.

Beyond the linear model, the reduced Einstein equations are solved for flat
expanding data: any initial scale factor and expansion rate satisfying the
Hamiltonian constraint give a development on a neighbourhood of the slice, with
the wave gauge and all four field equations recovered and with uniqueness in
the same gauge. That is one symmetric family, not the general theorem, but it
is a nonlinear instance of the full chain from data to development.

The paper states the Choquet–Bruhat–Geroch theorem, which produces the unique
maximal globally hyperbolic development of arbitrary constraint-satisfying
data, and explains why that theorem cannot yet be stated, let alone proved, in
the present pointwise framework. The missing layers are identified and ordered
into a concrete roadmap: manifold Lorentzian geometry, Sobolev and elliptic
theory for the constraints, quasilinear hyperbolic existence in a suitable
gauge, and gauge/constraint propagation together with geometric maximality.

**Keywords:** general relativity · Cauchy problem · ADM constraints ·
Choquet–Bruhat–Geroch · wave equation · energy method · formal verification

---

## 1. Why a separate paper

Paper I answers questions of the form: *given this metric, what is its
curvature, and does it solve this field equation?* That is solution theory. It
is not existence theory. The statement that *arbitrary* constraint-satisfying
initial data have a development is a theorem of quasilinear hyperbolic PDE
theory, not a corollary of any curvature computation.

Keeping the two apart has three advantages. Paper I no longer carries an
open-ended PDE limitation that its results do not need. The Cauchy programme
gets a precise statement of its target and of its current frontier. And the
constraint and geodesic layers are recorded where a reader looking for the
initial-value problem will find them, rather than as a short section in a paper
about exact solutions.

The division is also honest about dependencies. The constraint layer is
pointwise: it checks the constraint *expressions* once the metric, its spatial
curvature and the derivative of the extrinsic curvature are supplied. It does not construct an intrinsic manifold, derive the spatial curvature
intrinsically from the metric, or solve the constraints. The geodesic layer proves local existence on a
coordinate domain. Neither is a substitute for the PDE layer, and this paper
does not present them as one.

## 2. Initial data and the constraint equations

In the ADM 3+1 decomposition, a spacetime is foliated by spacelike slices
$\Sigma_t$. On a slice $\Sigma$, the initial data consist of a Riemannian
3-metric $h_{ij}$, a symmetric extrinsic curvature $K_{ij}$, and the
3-dimensional scalar curvature ${}^{3}R$ determined by $h$. The vacuum
constraints are

$$
H={}^{3}R+(\operatorname{tr}K)^2-K_{ij}K^{ij}=0,
\qquad
M_i=\nabla_j K^i{}_j-\nabla_i\operatorname{tr}K=0.
$$

The Hamiltonian constraint fixes the scalar curvature of the slice in terms of
the extrinsic curvature; the momentum constraint fixes the divergence of
$K$. They are four equations for the twelve components of $(h,K)$, so the
initial data are not arbitrary: four degrees of freedom are constrained, and
the remaining freedom is the physical gravitational data.

The simplest reduction is a moment of time symmetry, $K=0$, where
$H={}^{3}R$. A scalar-flat slice is therefore vacuum data. Under maximal
slicing, $\operatorname{tr}K=0$, the Hamiltonian constraint becomes
${}^{3}R=K_{ij}K^{ij}$. Constant extrinsic curvature satisfies the momentum
constraint, but not every constant $K$ satisfies the Hamiltonian constraint:
flat space with $K=0$ is vacuum, while flat space with
$K=\mathrm{diag}(1,1,0)$ has $H=2$. The constraints are therefore not
automatic, and the non-vacuum example is included precisely to make that point.

For a flat expanding family of slices, $a(t)=1+Ht+t^2$, the slices carry
${}^{3}R=0$ and $K_{ij}=-aa'\delta_{ij}$, so $\operatorname{tr}K=-3a'/a$ and
the Hamiltonian value is purely kinetic, $(\operatorname{tr}K)^2-K_{ij}K^{ij}
=6(a'/a)^2$; the momentum constraint vanishes because the data are spatially
constant. An independent numerical evaluation of the extrinsic curvature of
these slices recovers the extrinsic curvature, its trace and the Hamiltonian
value to $1.3\times10^{-7}$, the level of discretisation noise, so the
constraint data used in the development are not merely assumed consistent but
checked against the closed forms.

The flat case is not special. For a spatially curved slicing the spatial metric
is $h_{ij}=(a\psi)^2\delta_{ij}$ in isotropic coordinates, and the extrinsic
curvature read off from the metric is still $K_{ij}=-(a'/a)h_{ij}$. In mixed
form $K^i{}_j=-(a'/a)\delta^i{}_j$ is spatially constant, so the momentum
constraint vanishes identically for every conformal factor, and the kinetic
combination $(\operatorname{tr}K)^2-K_{ij}K^{ij}$ is still $6(a'/a)^2$. The
spatial curvature enters only through ${}^{3}R$: the Hamiltonian constraint
value of such data is ${}^{3}R+6(a'/a)^2$, and for curvature $k$ the closed form
is $6(a'/a)^2+6k/a^2$. The curvature term itself is not assumed: differentiating
the Christoffel symbols of $(a\psi)^2\delta_{ij}$ gives a Ricci tensor equal to
$(2k/s^2)\delta_{ij}$ with $s=1+k|x|^2/4$, hence ${}^{3}R=6k/a^2$ on the slice.
With the data condition $3((a')^2+k)=\Lambda a^2$ the Hamiltonian constraint
therefore takes the value $2\Lambda$, which is exactly the condition used to
set up the development. The numerical pass confirms the extrinsic curvature,
its trace, the kinetic combination and the curvature term on the curved slicing
$k=0.3$ to $9.4\times10^{-7}$, tying the curvature term to the computed
Einstein tensor through $2G_{tt}={}^{3}R+(\operatorname{tr}K)^2-K_{ij}K^{ij}$.
So both constraints are controlled for curved expanding data as well, not only
for the flat family.

The development checks these equations once $h$, $K$, ${}^{3}R$ and the
derivative of $K$ are supplied. A coordinate layer computes the spatial Riemann
tensor from a metric field and the derivative of $K$ from the extrinsic
curvature field, and rebuilds the Minkowski data end to end. A nonconstant
warped metric,
$$
h=dx_0^2+(1+x_0^2)\left(dx_1^2+dx_2^2\right),
$$
gives $R_{0101}=-1$, so the derived curvature is not merely the flat
constant case. At the field level, the construction leaves the metric
regularity, Christoffel and vacuum-constraint hypotheses explicit. The result
is a global coordinate wrapping with isometric transition compatibility, not
arbitrary multi-chart gluing.

Two restrictions matter for what follows. First, ${}^{3}R$ remains an input to
the constraint check: the development verifies the constraint equation rather
than constructing ${}^{3}R$ intrinsically on a manifold. Second, $h$ and $K$
are matrix fields in a coordinate system, not geometric tensors on an arbitrary
3-manifold. The development therefore establishes the *algebra* of the
constraints, which is exactly what a pointwise account can do, and stops short
of the geometric data a Cauchy theorem needs.

## 3. The geodesic Cauchy problem

A geodesic $x^\mu(\lambda)$ obeys

$$
\frac{d^2x^\mu}{d\lambda^2}
+\Gamma^\mu{}_{\rho\sigma}
\frac{dx^\rho}{d\lambda}
\frac{dx^\sigma}{d\lambda}=0.
$$

Writing $z=(x,\dot x)$, this becomes the first-order autonomous system

$$
\dot z=F(z),
\qquad
F(x,v)=\left(v,-\Gamma(x)(v,v)\right).
$$

For $C^1$ Christoffel symbols, Picard–Lindelöf gives a solution on some
interval $(-\varepsilon,\varepsilon)$ for every initial position and
velocity, and uniqueness on any interval where $F$ is Lipschitz. In flat
space the solution is the straight line
$x^\mu(\lambda)=x^\mu_0+\lambda v^\mu_0$.

This is local existence for test particles. It is stated for a Christoffel
field on a coordinate domain, not for a connection on a manifold, and it proves
no global continuation or maximal-interval theorem. It is the natural ODE
shadow of the initial-value problem, not the field-equation Cauchy problem.

## 4. A PDE Cauchy theorem: the wave equation

The constraint and geodesic layers are not yet a PDE existence theorem for the
field equations. The first PDE layer is the one-dimensional wave equation

$$
\partial_t^2u=\partial_x^2u.
$$

For initial position $f$ and velocity $g$, the d'Alembert solution is

$$
u(t,x)=\frac{f(x+t)+f(x-t)}2
+\frac12\int_{x-t}^{x+t}g(s)\,ds.
$$

Assuming $f$ has first and second derivatives and $g$ is $C^1$, the
formula is proved to satisfy the wave equation for every $(t,x)$, with
$u(0,x)=f(x)$ and $\partial_tu(0,x)=g(x)$. The proof uses the fundamental
theorem of calculus and the chain rule; it is a genuine PDE theorem, not a
citation.

The energy of a solution on an interval $[0,L]$ is

$$
E(t)=\frac12\int_0^L
\left(u_t^2+u_x^2\right)dx.
$$

For homogeneous Dirichlet data, differentiation under the integral and
integration by parts give

$$
\frac{dE}{dt}=0.
$$

Vanishing energy forces $u_t=0$ and $u_x=0$, and hence $u$ is constant in
time; with zero initial data it vanishes. This gives zero-data uniqueness in
the interior and, with the Dirichlet endpoints, on the closed interval.
Applying the same argument to the difference of two solutions gives
general-data uniqueness for solutions with the same Cauchy and boundary data.

The construction extends to a three-dimensional spatial box. The energy
$$
E(t)=\frac12\int_{\mathrm{Box}}
\left(u_t^2+|\nabla u|^2\right)d^3x
$$
is conserved for $u_{tt}=\Delta u$ under homogeneous Dirichlet data. The box
divergence theorem turns the time derivative of the energy into a boundary
flux, which vanishes. Zero energy forces $u_t=0$ and $\nabla u=0$, and time
integration gives zero-data uniqueness; the difference argument then gives
general-data uniqueness on the closed box.

This is a real Cauchy theorem in the sense that the data are arbitrary
functions with the stated differentiability, and the formula is proved to have
the required derivatives. It is deliberately narrow: the equation is linear,
constant-coefficient and posed on a box. There is no quasilinear term, no
gauge, no constraint propagation and no curved spatial geometry. It is a model
of the reduced wave equations, not a proof of local existence for the Einstein
equations.

On top of the scalar wave model, the linearized Einstein equations in wave
gauge are represented by a perturbation $h$ with
$\Box\bar h_{\mu\nu}=0$, where
$\bar h_{\mu\nu}=h_{\mu\nu}-\tfrac12\eta_{\mu\nu}h$. The transverse–traceless
plane wave is a concrete instance. The manifold-level derivation of the
linearized Einstein equations from a gauge choice remains open.

## 5. The target: Choquet–Bruhat–Geroch

The theorem this programme aims at is the following, stated here in its
standard smooth form.

> **Theorem (Choquet–Bruhat–Geroch).** Let $\Sigma$ be a smooth
> three-dimensional manifold, $h$ a smooth Riemannian metric on $\Sigma$,
> and $K$ a smooth symmetric $(0,2)$-tensor on $\Sigma$. Suppose
> $(h,K)$ satisfies the vacuum constraint equations. Then there exists a
> spacetime $(M,g)$ solving the vacuum Einstein equations and an embedding
> $\Sigma\to M$ inducing $h$ and $K$, which is maximal among globally
> hyperbolic developments and unique up to isometry.

The local existence and uniqueness half is Choquet-Bruhat's theorem [4],
developed in her book [8] and recounted in the arXiv historical account [9];
the maximal-development and uniqueness half is the Choquet–Bruhat–Geroch paper
[1], with a Zorn-free construction by Sbierski [2]. Survey treatments are
Rendall [3] and Chruściel [7]. The two founding papers [1,4] predate arXiv and
have no arXiv version.

This theorem is **not** established anywhere in the present development, is not
assumed, and is not a hidden hypothesis of any result in Paper I. It is
recorded here as the target, with its hypotheses and conclusion, so that the
distance to it is visible.

## 6. What is missing

Four layers separate the present pointwise development from the theorem above.

1. **Manifold and Lorentzian geometry.** A Cauchy development needs a smooth
   3-manifold $\Sigma$, a Lorentzian 4-manifold $M$, an embedding, an
   induced metric, an extrinsic curvature and isometries. The present metric is
   a matrix with a proved inverse at a point. The coordinate layer derives the
   spatial Riemann tensor and the momentum derivative from component fields and
   reconstructs the Minkowski data, but it does not construct an intrinsic
   manifold curvature or an arbitrary atlas. The horizon-regular
   Eddington–Finkelstein metric and inverse are available at coordinate level,
   including at $r=2M$, and its coordinate Ricci tensor is proved flat directly
   there, but they are not a Cauchy development. The only proved coordinate
   gluing is the Eddington–Finkelstein–Schwarzschild exterior overlap, via a
   metric pullback identity. Smooth-manifold theory is available, but there is
   no pseudo-Riemannian layer, no manifold Levi-Civita connection and no
   causality theory.
2. **Sobolev spaces and the constraint problem.** The theorem is usually stated
   for Sobolev data $H^s$ with $s$ large, or for smooth data. Available Sobolev
   theory works on $\mathbb{R}^n$, not on manifolds, and there is no elliptic
   theory for solving the constraints. The present development checks the
   constraints; it does not solve them. The established examples are a 1D $H^1$
   embedding and trace estimate, a 3D box $H^1$ norm, the Brill–Lindquist
   harmonic conformal factor on $\mathbb{R}^3\setminus\{0\}$, a curved
   Schwarzschild–de Sitter slice with ${}^{3}R=2\Lambda$, and flat FLRW data.
   General elliptic constraint solving on an arbitrary 3-manifold remains
   outside.
3. **Quasilinear hyperbolic existence.** In harmonic or wave gauge the vacuum
   Einstein equations become a quasilinear symmetric hyperbolic system. Local
   existence for that system is the analytic core of [4]. No available PDE
   theorem supplies it. The surveyed machine-checked PDE projects are elliptic
   or Navier–Stokes formalisations; the 2026 Navier–Stokes blow-up certificates
   treat a parabolic system and prove finite-time breakdown, not local
   well-posedness of the quasilinear hyperbolic Einstein system, so they do not
   supply this layer. The linear wave theorem of §4 is a constant-coefficient
   model, not this layer.
4. **Gauge and constraint propagation, then maximality.** One must show that a
   reduced solution satisfies the gauge condition and the full Einstein
   equations, that the constraints propagate, and that developments patch to a
   maximal one. The first two are machine-checked for flat expanding data
   (§7.4); the general case and maximality are open here. Propagation uses the contracted Bianchi identity, which is
   proved in the general coordinate framework. Maximality needs the Zorn
   argument of [1] or the construction of [2]. The coordinate-level isometry
   and embedding theory exists, but geometric four-dimensional Lorentzian
   patching and isometric amalgamation remain open.

Layers 1, 3 and 4 are this paper's goal: the full Choquet–Bruhat–Geroch
theorem. Layer 2 is the subject of a separate paper on elliptic constraint
solving on arbitrary 3-manifolds, which Paper II takes as an input rather than
reproving.

## 7. A roadmap

The layers above suggest an order in which the work can be made checkable.

| Milestone | Physics content | Current status |
| --- | --- | --- |
| M0 | Linear 3D wave model on a box: energy, conservation, zero-energy, zero-data and general-data uniqueness | **Done** for the constant-coefficient wave equation on a closed box, under explicit regularity and Dirichlet data |
| M0.5 | Linearized Einstein equations in wave gauge | **Interface** for wave-gauge perturbations with $\Box\bar h=0$, including a transverse–traceless plane-wave instance; not a manifold derivation |
| M1 | Smooth manifolds, Lorentzian metrics, Levi-Civita connection, curvature, causality, Bianchi | **Done at coordinate and global-coordinate scope**, including a horizon-regular Eddington–Finkelstein metric and inverse with direct Ricci flatness at the horizon, a Kruskal–Szekeres chart with a certified nondegenerate metric across the horizon, and isometric coordinate transitions preserving the induced metric and initial data, including a proved Eddington–Finkelstein–Schwarzschild exterior overlap; arbitrary multi-chart gluing and geometric patching remain outside |
| M2 | Manifold Sobolev spaces $H^s$, trace and embedding estimates, constraint data | **Done at 1D/3D-box Sobolev and curved-slice scope**: coordinate regularity, derived spatial curvature and momentum derivative, Minkowski and exterior Schwarzschild manifold-level instances, Brill–Lindquist conformal factor, Schwarzschild–de Sitter slice, flat FLRW data; general elliptic solving remains outside |
| M3 | Harmonic/wave gauge and the reduced quasilinear hyperbolic system | **Done at linearized 3D box and nonlinear FLRW scope for any spatial curvature**: directional plane waves, superposition of co-propagating profiles, interference of waves travelling in different directions, harmonic gauge condition, linearized-box existence, arbitrary smooth profiles along a direction, and the FLRW reduced Einstein evolution equation $2aa''+(a')^2+k=\Lambda a^2$ with local existence and same-gauge uniqueness for every $k$; full $H^s(\mathbb{R}^3)$ quasilinear existence remains outside |
| M4 | Gauge recovery and constraint propagation | **Done at linearized 3D box and nonlinear FLRW scope for any spatial curvature**: Bianchi constraint-propagation split, linearized gauge recovery, and FLRW propagation recovering the full Einstein equation for flat and curved slicings; non-symmetric nonlinear 4D $H^s$ propagation remains outside |
| M5 | Maximal development | **Done at abstract and 1D open-domain scope**: maximal existence and amalgamation uniqueness for an ordered development system, isometry invariance of causal structure and of the induced slice metric, agreement of developments along isometric overlaps, and isometry invariance of the development relation; geometric 4D Lorentzian patching remains outside |
| M6 | Cross-checks against explicit solutions | **Done at explicit coordinate and $t=0$ slice scope**: Schwarzschild, Schwarzschild–de Sitter, Kerr and FLRW satisfy the 4D field equations and agree with their initial slices |

M0 is complete for the linear constant-coefficient wave model; it is a model
result, not an Einstein theorem. M0.5 is a coordinate-level interface for the
linearized wave-gauge equations, not a proof of the manifold-level reduction.
M1 is complete at coordinate scope: coordinate Christoffel, Riemann,
Ricci, scalar and Einstein tensors, timelike/null/spacelike classification,
covariant derivatives, torsion-freeness, metric compatibility, a coordinate
Cauchy surface, Minkowski global hyperbolicity, the general second and
contracted Bianchi identities, and the invariance of causal structure,
global hyperbolicity and the induced slice metric under isometric coordinate
changes. The Eddington–Finkelstein chart is a concrete instance with direct
Ricci flatness, including at the horizon. Isometric coordinate transitions are
checked, including compatibility of induced initial data and the
Eddington–Finkelstein–Schwarzschild exterior overlap; arbitrary multi-chart
gluing remains open. M2 is complete
at 1D/3D-box Sobolev and curved-slice scope, but general elliptic constraint
solving on arbitrary 3-manifolds is open. M3 and M4 are complete at
linearized-box and nonlinear-FLRW scope; the non-symmetric nonlinear 4D
$H^s$ problem is open. M5 is complete at abstract and 1D open-domain
scope, while geometric Lorentzian patching remains open. M6 is complete at
explicit coordinate and $t=0$ slice scope.

### 7.1 The theorem that is missing

The Choquet–Bruhat–Geroch theorem is the statement that the initial value
problem for the Einstein equations has a solution and that the solution is as
large as possible. Concretely: let $\Sigma$ be a connected orientable
3-manifold, let $(h,K)$ be initial data on $\Sigma$ satisfying the Hamiltonian
and momentum constraints, with $h$ complete and of Sobolev regularity
$H^s_{\mathrm{loc}}(\Sigma)$, $s>5/2$. Then there is a globally hyperbolic
spacetime $(M,g)$ with an embedding $\iota:\Sigma\to M$ whose induced first and
second fundamental forms are $(h,K)$ and whose metric satisfies the Einstein
equations; among all such developments there is one that is maximal under
isometric embedding, and it is unique up to isometry.

No part of that statement is established today. The development proves
curvature identities, explicit solutions and model equations, but it has
neither a manifold-level globally hyperbolic spacetime nor a manifold-level
development, so even the conclusion of the theorem cannot be written down yet.
This subsection fixes the decomposition and the order in which the missing
layers should be built, so that each one has a checkable acceptance criterion
rather than a vague target.

### 7.2 Decomposition into layers

| Layer | What it must provide | What exists today | Acceptance criterion |
| --- | --- | --- | --- |
| C1. Manifold Lorentzian geometry | Smooth atlas, Lorentzian metric, time and causal orientation, Cauchy surface and global hyperbolicity, isometry of spacetimes, restriction of a development to a coordinate chart | M1 at coordinate and global-coordinate scope: coordinate spacetimes, coordinate curvature, coordinate Cauchy surface, Minkowski global hyperbolicity, isometric coordinate transitions, isometry invariance of causal structure and of the induced slice metric | A globally hyperbolic predicate on manifold spacetimes, isometry laws, and a theorem that every coordinate chart of a globally hyperbolic spacetime induces a coordinate spacetime with a Cauchy surface |
| C2. Analysis on the slice | $H^s(\Sigma)$ as a Banach space with chart-invariant norm, trace and embedding theorems, constraint operator and its solvability as an input hypothesis | M2 at 1D/3D-box and curved-slice scope: one-dimensional embedding and trace estimates, a three-dimensional box norm, derived ADM constraints, explicit slices | $H^s$ spaces with the trace/embedding bounds for $s>5/2$, and an interface packaging a solution of the constraints; general elliptic solving stays a cited input |
| C3. Reduced local existence | Wave-gauge reduction of the Einstein equations and local existence/uniqueness for the quasilinear reduced system at $H^s$, $s>5/2$ | M3 at linearized 3D box and nonlinear FLRW scope for any spatial curvature: linearized box reduced existence, arbitrary smooth profiles along a direction, superposition of co-propagating profiles and interference of different directions, FLRW reduced existence for arbitrary constraint-satisfying initial scale factor and expansion rate at any $k$, and same-gauge uniqueness, curved slicings included | A theorem producing, for arbitrary smooth constraint data on a ball, a reduced solution on a neighbourhood of the slice, unique among reduced solutions with the same data |
| C4. Gauge recovery and propagation | A reduced solution satisfies the wave gauge and the full Einstein equations, and the constraints propagate, at the regularity of C3 | M4 at linearized-box and FLRW scope: linearized gauge recovery, full Einstein recovery for FLRW of any spatial curvature from the reduced evolution equation, the Bianchi constraint split, the composition producing flat and curved FLRW developments of arbitrary constraint-satisfying data, and the extrinsic-curvature constraints of flat and spatially curved expanding data, verified numerically to $1.3\times10^{-7}$ and $9.4\times10^{-7}$ | A theorem turning the C3 solution into a development of the given data, with no symmetry assumption |
| C5. Patching and maximality | Geometric amalgamation of developments along isometric boundaries, and the Zorn argument producing a maximal one, unique up to isometry | M5 at abstract and 1D open-domain scope: maximal existence and amalgamation uniqueness for an ordered development system, isometry invariance of the development relation, agreement of the slice data and of the development relation along isometric overlaps and along chains of them, and an interval instance | An amalgamation theorem for developments of the same data and a maximal development theorem whose uniqueness is isometry of spacetimes |
| C6. Statement and composition | The Choquet–Bruhat–Geroch theorem itself, with exactly the C1–C5 results as hypotheses and no additional assumptions | interfaces only | A theorem whose statement is §7.1 and whose proof is the composition of C1–C5 |

### 7.3 Ordering

The dependencies force the following order; C1 and C2 are independent and can
be built in parallel, everything else is sequential.

1. **C1 and C2 first.** C3 needs both a manifold-level slice with a Cauchy
   surface and $H^s$ data on it. Neither can be replaced by its coordinate-level
   or box-level shadow, because C4 and C5 quantify over developments rather than
   over solutions in a fixed chart.
2. **C3 before C4.** Gauge recovery is a statement about the solution C3
   produces; without local existence there is nothing to recover.
3. **C4 before C5.** Uniqueness of the maximal development uses that two
   developments with the same data agree on overlaps; that is constraint
   propagation, not a patching argument.
4. **C5 before C6.** Maximality and its uniqueness are the content of the last
   clause of §7.1.
5. **C6 last, and only when each earlier layer has met its acceptance
   criterion.** Until then the honest statement is the conditional one already
   recorded in the maximal-development interface, which is a statement over
   hypotheses, not the theorem.

### 7.4 Nearest target

The nearest milestone is not the full theorem but C3 restricted to smooth data
in a fixed gauge. It gives a machine-checked local Cauchy theorem for a
neighbourhood of the slice, avoids both the $H^s$ theory of C2 and the
maximality problem of C5, and is the first layer whose statement is meaningful
without any of the later ones. The acceptance criterion is a theorem
constructing a development from smooth constraint data on a ball, with
uniqueness among reduced solutions in the same gauge. The flat-FLRW instance of
that composition is now machine-checked: given an initial scale factor
$a_0\neq0$ and expansion rate $v_0$ satisfying the Hamiltonian constraint
$3v_0^2=\Lambda a_0^2$, there is a radius $\delta>0$ and a scale factor on
$(-\delta,\delta)$ with $a(0)=a_0$ and $a'(0)=v_0$ which solves the reduced
evolution equation $2aa''+(a')^2=\Lambda a^2$ and, by constraint propagation,
the full four-dimensional Einstein equations at every regular chart point.
Uniqueness in the same gauge is the companion statement: two phase-space
curves solving the reduced equation on a common interval, staying in the same
safe neighbourhood of the shared initial point and agreeing there at $t=0$,
coincide. What the criterion still requires is the non-symmetric case. The
The reduced equation is not restricted to flat slices: with spatial curvature
$k$ it reads $2aa''+(a')^2+k=\Lambda a^2$, and the same local existence and
same-gauge uniqueness hold for every $k$, with the safe ball around the initial
data unchanged. Constraint propagation carries the same curvature term: the
weighted Hamiltonian constraint $a\,(3(a')^2+3k-\Lambda a^2)$ has zero
derivative, so an initially satisfied constraint stays satisfied and the full
four-dimensional Einstein equations of the curved metric follow at every
regular chart point. Curved data therefore have a development exactly as flat
data do, with $3v_0^2+3k=\Lambda a_0^2$ replacing $3v_0^2=\Lambda a_0^2$. The
numerical pass reproduces the curved closed forms, including the Einstein
tensor that the recovery produces (the $k=0.3$ slicing, $1.2\times10^{-6}$).
The exact curved instance is the Milne slicing: `a(t) = 1 + t` with `k = -1`
and `Λ = 0` has `3(a')^2 + 3k = 0` at `t = 0`, satisfies the reduced equation
identically, and its full four-dimensional Einstein tensor vanishes. The
numerical pass confirms both the vanishing field equations and the constraint
relation for this metric to $1.0\times10^{-6}$, so a curved, constraint-
satisfying development is checked end to end rather than only in existence.

The first genuinely anisotropic data are also solved. On the flat 3-metric, a
diagonal extrinsic curvature $K_{ij}=-p_i\delta_{ij}$ has trace
$-(p_1+p_2+p_3)$ and square $p_1^2+p_2^2+p_3^2$, so the Hamiltonian constraint
vanishes exactly when the Kasner conditions $\sum p_i=\sum p_i^2=1$ hold, and
the momentum constraint vanishes because the data do not depend on the spatial
coordinates. The diagonal Bianchi I metric
$a_i(t)=(1+t)^{p_i}$ with $K_{ij}=-(p_i/(1+t))h_{ij}$ is the exact vacuum
development of those data: its Einstein tensor vanishes identically, and the
numerical pass reproduces the extrinsic curvature, its trace, the kinetic
combination and the vanishing Hamiltonian value to $1.7\times10^{-8}$. It also
checks the development as a flow rather than as a sequence of slices: the closed
form is differentiated in time and matched against the computed extrinsic
curvature, confirming that the metric shears against twice the extrinsic
curvature and that the mixed extrinsic curvature is carried along its own trace,
to $2.2\times10^{-9}$. The data
are not symmetric under any spatial rotation unless the exponents coincide, so
the symmetric ansatz is no longer what makes the development work.

The first data whose spatial dependence is not radial are recorded as well. On
the chart the conformal factor `s = 1 + x` gives the metric `h = s^4 δ`; its
Ricci tensor is `diag(4, -2, -2)/s^2`, so the slice is curved, while its scalar
curvature vanishes identically. With vanishing extrinsic curvature the momentum
constraint is trivial and the Hamiltonian value is exactly zero, so these are
vacuum constraint data at a moment of time symmetry whose spatial geometry is
neither flat nor homogeneous. The numerical pass recovers the Einstein tensor
`diag(0, 4, -2, -2)/s^2` to $8.0\times10^{-8}$ and confirms the vanishing
scalar curvature to $1.5\times10^{-7}$, so the constraint is checked on data
whose curvature does not vanish, rather than on a flat control.

What still separates this from the theorem is the non-symmetric case in full
generality. The anisotropic data are spatially homogeneous, so the reduced
equations they satisfy are ordinary differential equations in time; the planar
data drop homogeneity but sit at a moment of time symmetry, so the development
they need is precisely what the local existence theorem has to supply.

The $H^s$ version, the general gauge-recovery step and maximality then follow in the
order above.

## 8. Relation to Paper I

The development in Paper I contains the
constraint, geodesic, wave, energy, uniqueness, coordinate, Bianchi, Sobolev,
reduced-Cauchy, gauge-recovery, maximal-development and explicit-development
layers discussed here, together with the solution theory, the alternative
theories and the numerical pass. The Cauchy-problem layers are this paper's
contribution to that development. The remainder of Paper I is the written
account of the exact solutions.

The two papers share a boundary. Paper I proves that explicit metrics solve
their field equations on their coordinate domains; this paper asks whether
arbitrary data have a development at all. The explicit solutions are the test
cases for M6, not a proof of existence for other data. Conversely, a future
proof of Choquet–Bruhat–Geroch would not replace the metric-level computations
of Paper I: it would supply the existence theorem those computations currently
take for granted when they exhibit a solution.

## 9. Reproducibility and trust

The development is machine-checked: every statement that is asserted as
established is proved from its hypotheses, and the logical basis is that of the
standard foundations of mathematics. Where an analytic input is not proved —
the general elliptic solution of the constraints — it is named as an input
rather than assumed silently. An independent numerical pass evaluates the same
tensors in double precision and reproduces the closed forms to the stated
accuracy, including the extrinsic curvature of the expanding slices and the two
constraint combinations it enters. The per-statement status and the engineering details of the check are
maintained with the source and are not part of this account.

The mathematical content is the content of this paper; the numerical pass is a
cross-check, not a substitute for proof.

## 10. What is not claimed

- No proof of the Choquet–Bruhat–Geroch theorem.
- No local existence theorem for the non-symmetric four-dimensional
  quasilinear Einstein equations in $H^s(\mathbb{R}^3)$. The established
  existence results are the linearized 3D wave-gauge box, the nonlinear flat
  FLRW reduced equation, and the flat-FLRW development of arbitrary
  constraint-satisfying initial data obtained by composing the two; the general
  1952 Choquet–Bruhat theorem without symmetry remains open.
- No solution of the constraint equations on arbitrary 3-manifolds, and no
  manifold $H^s$ Sobolev theory. The established results are the 1D $H^1$
  embedding and trace inequality, the 3D closed-box $H^1$ norm, derived 3D
  curvature and nonlinear ADM constraints, the Brill–Lindquist conformal
  factor, the curved Schwarzschild–de Sitter slice, and flat FLRW data.
- No global existence or maximal-interval theorem for geodesics.
- No arbitrary multi-chart manifold gluing or general curved global
  hyperbolicity. The established M1 layer is coordinate-level.
- No global uniqueness theorem for the wave Cauchy problem. The established
  results are zero-data uniqueness on a closed interval and general-data
  uniqueness for solutions with the same Cauchy and boundary data, both under
  explicit regularity.
- 3D wave energy conservation and uniqueness are for the linear
  constant-coefficient wave equation on a closed box, not for the Einstein
  equations.
- The linearized wave-gauge layer is a coordinate-level interface, not a
  manifold-level derivation of the linearized Einstein equations.
- M1–M6 have machine-checked instances only at the scopes stated in §7.
  Arbitrary multi-chart 3-manifold gluing, general elliptic constraint solving,
  full non-symmetric $H^s(\mathbb{R}^3)$ quasilinear hyperbolic local
  existence, and geometric 4D Lorentzian patching remain open.
- No result is assumed silently: where an input is not proved, it appears as an
  explicit hypothesis. The statement of §5 is prose with references; it is not
  proved in the development.

## References

1. Y. Choquet-Bruhat, R. Geroch. *Global aspects of the Cauchy problem in general relativity.* Comm. Math. Phys. 14 (1969) 329–335. doi:10.1007/BF01645389. No arXiv version.
2. J. Sbierski. *On the existence of a maximal Cauchy development for the Einstein equations — a dezornification.* arXiv:1309.7591 (2013).
3. A. D. Rendall. *Theorems on existence and global dynamics for the Einstein equations.* Living Rev. Relativ. 8 (2005) 6. arXiv:gr-qc/0505133.
4. Y. Choquet-Bruhat. *Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires.* Acta Math. 88 (1952) 141–225. doi:10.1007/BF02392131. No arXiv version.
5. R. M. Wald. *General Relativity.* University of Chicago Press, 1984.
6. A. Vergara Gil. *A Machine-Checked Solution Theory of General Relativity and Its Alternatives.* Companion manuscript, 2026.
7. P. T. Chruściel. *Cauchy problems for the Einstein equations: an introduction.* Lecture notes, 2018. https://homepage.univie.ac.at/piotr.chrusciel/teaching/Cauchy/Roscoff.pdf
8. Y. Choquet-Bruhat. *General Relativity and the Einstein Equations.* Oxford Mathematical Monographs, Oxford University Press, 2009.
9. Y. Choquet-Bruhat. *Beginnings of the Cauchy problem.* arXiv:1410.3490 (2014).
