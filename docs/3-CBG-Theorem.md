# The Choquet–Bruhat–Geroch Theorem

*What the theorem says, and how far the formalisation reaches*

**Alex Vergara Gil**

3 December 2026

> **Third of four accounts.** This account has one goal: to state the
> Choquet–Bruhat–Geroch theorem precisely and to account for exactly which of
> its layers are formalised, which are partial, and which are absent. It does
> not claim the theorem. The second account establishes the developments that
> exist; this one measures the distance from them to the theorem.

---

## Abstract

The Choquet–Bruhat–Geroch theorem produces the unique maximal globally
hyperbolic development of arbitrary constraint-satisfying initial data. It is
the statement that converts the initial-value formulation of general relativity
from a computational recipe into an existence theory. This account states the
theorem in its standard smooth and Sobolev forms, explains why the present
pointwise framework cannot even write down its conclusion, and decomposes the
distance into six layers: manifold Lorentzian geometry, analysis on the slice,
reduced local existence, gauge recovery and constraint propagation, patching and
maximality, and the composition itself.

Each layer is recorded with what exists today and with an acceptance criterion
that is a mathematical statement rather than a programme. The present
development reaches the coordinate and global-coordinate scope of the first
layer, the box and curved-slice scope of the second, the linearized and isotropic
scope of the third and fourth, and the abstract scope of the fifth. The sixth
exists only as an interface. The layers are ordered by dependency, and the
nearest target—reduced local existence for smooth data in a fixed gauge—is
identified together with the part of it that is already machine-checked.

No part of the theorem is proved here, none is assumed, and none is a hidden
hypothesis of any result in the other accounts.

**Keywords:** general relativity · Cauchy problem ·
Choquet–Bruhat–Geroch · global hyperbolicity · maximal development ·
formal verification

---

## 1. The theorem

The theorem this account is about is the following, stated first in its
standard smooth form and then at the regularity actually used.

> **Theorem (Choquet–Bruhat–Geroch, smooth form).** Let $\Sigma$ be a smooth
> three-dimensional manifold, $h$ a smooth Riemannian metric on $\Sigma$, and
> $K$ a smooth symmetric $(0,2)$-tensor on $\Sigma$. Suppose $(h,K)$ satisfies
> the vacuum constraint equations. Then there exists a spacetime $(M,g)$
> solving the vacuum Einstein equations and an embedding $\Sigma\to M$ inducing
> $h$ and $K$, which is maximal among globally hyperbolic developments and
> unique up to isometry.

The local existence and uniqueness half is Choquet-Bruhat's theorem [4],
developed in her book [8] and recounted in the arXiv historical account [9]; the
maximal-development and uniqueness half is the Choquet–Bruhat–Geroch paper
[1], with a Zorn-free construction by Sbierski [2]. Survey treatments are
Rendall [3] and Chru\'sciel [7]. The two founding papers [1,4] predate arXiv and
have no arXiv version.

At the regularity used in practice the statement reads as follows.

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
This account fixes the decomposition and the order in which the missing
layers should be built, so that each one has a checkable acceptance criterion
rather than a vague target.

## 2. Why the present framework cannot state it

The obstruction is not a missing lemma. A Cauchy development quantifies over a
Lorentzian four-manifold, an embedding and an isometry class of developments.
The present development works with a metric that is a matrix with a proved
inverse at a point, a coordinate chart, and derivative and contraction
operators on component fields. Four consequences follow, and they are the
reason the theorem is the subject of its own account.

1. **Manifold and Lorentzian geometry.** The coordinate layer derives the spatial
   Riemann tensor and the momentum derivative from component fields and
   reconstructs the Minkowski data, but it does not construct an intrinsic
   manifold curvature or an arbitrary atlas. The horizon-regular
   Eddington–Finkelstein metric and inverse are available at coordinate level,
   including at $r=2M$, and its coordinate Ricci tensor is proved flat directly
   there, but they are not a Cauchy development. The only proved coordinate
   gluing is the Eddington–Finkelstein–Schwarzschild exterior overlap, via a
   metric pullback identity. Smooth-manifold theory is available, but there is no
   pseudo-Riemannian layer, no manifold Levi-Civita connection and no causality
   theory.
2. **Analysis on the slice.** The theorem is usually stated for Sobolev data $H^s$
   with $s$ large, or for smooth data. Available Sobolev theory works on
   $\mathbb{R}^n$, not on manifolds, and there is no elliptic theory for solving
   the constraints. The present development checks the constraints; it does not
   solve them.
3. **Quasilinear hyperbolic existence.** In harmonic or wave gauge the vacuum
   Einstein equations become a quasilinear symmetric hyperbolic system. Local
   existence for that system is the analytic core of [4]. No available PDE
   theorem supplies it. The surveyed machine-checked PDE projects are elliptic or
   Navier–Stokes formalisations; the 2026 Navier–Stokes blow-up certificates
   treat a parabolic system and prove finite-time breakdown, not local
   well-posedness of the quasilinear hyperbolic Einstein system. The linear wave
   theorem of the second account is a constant-coefficient model, not this layer.
4. **Patching and maximality.** One must show that developments agree on
   overlaps, that they amalgamate, and that a maximal one exists and is unique
   up to isometry. Propagation uses the contracted Bianchi identity, which is
   proved in the general coordinate framework. Maximality needs the Zorn
   argument of [1] or the construction of [2]. The coordinate-level isometry and
   embedding theory exists, but geometric four-dimensional Lorentzian patching
   and isometric amalgamation remain open.

## 3. The layers

The layers are named C1–C6. For each, the table records what it must provide,
what exists today, and the acceptance criterion that would close it. The second
layer, the elliptic problem of solving the constraints, is large enough to have
a plan of its own, *The Einstein Constraint Equations on Compact
Three-Manifolds*, which is a companion to this account rather than a separate
one.

| Layer | What it must provide | What exists today | Acceptance criterion |
| --- | --- | --- | --- |
| C1. Manifold Lorentzian geometry | Smooth atlas, Lorentzian metric, time and causal orientation, Cauchy surface and global hyperbolicity, isometry of spacetimes, restriction of a development to a coordinate chart | M1 at coordinate and global-coordinate scope: coordinate spacetimes, coordinate curvature, coordinate Cauchy surface, Minkowski global hyperbolicity, isometric coordinate transitions, isometry invariance of causal structure and of the induced slice metric | A globally hyperbolic predicate on manifold spacetimes, isometry laws, and a theorem that every coordinate chart of a globally hyperbolic spacetime induces a coordinate spacetime with a Cauchy surface |
| C2. Analysis on the slice | $H^s(\Sigma)$ as a Banach space with chart-invariant norm, trace and embedding theorems, constraint operator and its solvability as an input hypothesis | M2 at 1D/3D-box and curved-slice scope: one-dimensional embedding and trace estimates, a three-dimensional box norm, derived ADM constraints, explicit slices | $H^s$ spaces with the trace/embedding bounds for $s>5/2$, and an interface packaging a solution of the constraints; general elliptic solving stays a cited input |
| C3. Reduced local existence | Wave-gauge reduction of the Einstein equations and local existence/uniqueness for the quasilinear reduced system at $H^s$, $s>5/2$ | M3 at linearized 3D box and nonlinear FLRW scope for any spatial curvature: linearized box reduced existence, arbitrary smooth profiles along a direction, superposition of co-propagating profiles and interference of different directions, FLRW reduced existence for arbitrary constraint-satisfying initial scale factor and expansion rate at any $k$, and same-gauge uniqueness, curved slicings included | A theorem producing, for arbitrary smooth constraint data on a ball, a reduced solution on a neighbourhood of the slice, unique among reduced solutions with the same data |
| C4. Gauge recovery and propagation | A reduced solution satisfies the wave gauge and the full Einstein equations, and the constraints propagate, at the regularity of C3 | M4 at linearized-box and FLRW scope: linearized gauge recovery, full Einstein recovery for FLRW of any spatial curvature from the reduced evolution equation, the Bianchi constraint split, the composition producing flat and curved FLRW developments of arbitrary constraint-satisfying data, and the extrinsic-curvature constraints of flat and spatially curved expanding data, verified numerically to $1.3\times10^{-7}$ and $9.4\times10^{-7}$ | A theorem turning the C3 solution into a development of the given data, with no symmetry assumption |
| C5. Patching and maximality | Geometric amalgamation of developments along isometric boundaries, and the Zorn argument producing a maximal one, unique up to isometry | M5 at abstract and 1D open-domain scope: maximal existence and amalgamation uniqueness for an ordered development system, isometry invariance of the development relation, agreement of the slice data and of the development relation along isometric overlaps and along chains of them, and an interval instance | An amalgamation theorem for developments of the same data and a maximal development theorem whose uniqueness is isometry of spacetimes |
| C6. Statement and composition | The Choquet–Bruhat–Geroch theorem itself, with exactly the C1–C5 results as hypotheses and no additional assumptions | interfaces only | A theorem whose statement is §1 and whose proof is the composition of C1–C5 |

## 4. The milestones

The layers are large, and each is built from many smaller results. The
milestones below record, at the granularity of the physics rather than of the
layers, which parts of the programme are done.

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

## 5. Ordering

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
   clause of §1.
5. **C6 last, and only when each earlier layer has met its acceptance
   criterion.** Until then the honest statement is the conditional one already
   recorded in the maximal-development interface, which is a statement over
   hypotheses, not the theorem.

## 6. The nearest target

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
coincide. What the criterion still requires is the non-symmetric case. The instances
that realise it so far—the isotropic family at every spatial curvature, the
anisotropic Bianchi I family and the time-symmetric inhomogeneous slice—are
reported in the second account, together with the numerical checks of their
data. None of them is the theorem; each is one more data set for which the
reduced solution is known.

## 7. What is not claimed

- No proof of the Choquet–Bruhat–Geroch theorem, in any regularity.
- No manifold-level globally hyperbolic spacetime, and therefore no
  manifold-level development.
- No solution of the general constraint equations, and no $H^s$ theory on a
  manifold.
- No quasilinear local existence for the non-symmetric Einstein system.
- No geometric patching of developments, and no maximality theorem beyond the
  abstract ordered-development model.
- The layers recorded as done are done at the scopes stated in the tables; a
  scope is not a proof of the layer.

## 8. Reproducibility

Every statement asserted as established in this account is machine-checked from
its hypotheses, and the logical basis is that of the standard foundations of
mathematics. The engineering details, the per-statement status and the audit are
maintained with the source and are not part of the exposition. The numerical
pass reported in the first two accounts is a cross-check of the closed forms; it
is not evidence for any layer of the theorem.

This account contains no proof of its own: it states the theorem, records the
layers, and cites the two other accounts for the instances that populate them.

## References

1. Y. Choquet-Bruhat, R. Geroch. *Global aspects of the Cauchy problem in general relativity.* Comm. Math. Phys. 14 (1969) 329–335. doi:10.1007/BF01645389. No arXiv version.
2. J. Sbierski. *On the existence of a maximal Cauchy development for the Einstein equations — a dezornification.* arXiv:1309.7591 (2013).
3. A. D. Rendall. *Theorems on existence and global dynamics for the Einstein equations.* Living Rev. Relativ. 8 (2005) 6. arXiv:gr-qc/0505133.
4. Y. Choquet-Bruhat. *Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires.* Acta Math. 88 (1952) 141–225. doi:10.1007/BF02392131. No arXiv version.
5. R. M. Wald. *General Relativity.* University of Chicago Press, 1984.
6. A. Vergara Gil. *The Einstein Field Equations, Formalised.* First account of the series, 2026.
7. P. T. Chruściel. *Cauchy problems for the Einstein equations: an introduction.* Lecture notes, 2018. https://homepage.univie.ac.at/piotr.chrusciel/teaching/Cauchy/Roscoff.pdf
8. Y. Choquet-Bruhat. *General Relativity and the Einstein Equations.* Oxford Mathematical Monographs, Oxford University Press, 2009.
9. Y. Choquet-Bruhat. *Beginnings of the Cauchy problem.* arXiv:1410.3490 (2014).
10. A. Vergara Gil. *The Choquet–Bruhat–Geroch Theorem.* Third account of the series, 2026.
11. A. Vergara Gil. *Modified Theories of Gravity, Formalised.* Fourth account of the series, 2026.
