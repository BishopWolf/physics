# Everything Not Yet Achieved

*The open items of the series*

**Alex Vergara Gil**

3 December 2026

> **What this is.** The four accounts state what is established and, just as
> carefully, what is not. This list turns the second half into work items: one
> per gap, numbered, each with the statement that would close it and a pointer to
> the partial work that already exists. Nothing here is a theorem, and no item is
> claimed to be close.

---

## 1. How an item closes

An item closes when its *closing statement* — a mathematical statement, not a
programme — is proved from its hypotheses. A scope recorded in the third account
is not a closure: that account says, for each layer, how far the present
framework reaches, and reaching a scope is not reaching the layer.

The four accounts used to carry a section listing what they do not claim. Those
statements are items here instead, and the accounts point to the item that owns
each one, so that a gap appears once and with the statement that would close it.

The items are ordered by dependency. Several can be worked on in parallel; none
of them depends on an item that appears after it in its own group.

## 2. The theorem and its layers

The numbering of the layers is the third account's (Section 3); the milestones
that populate them are its Section 4. The closing statement of each item is the
acceptance criterion of the corresponding row of that table.

| Id | Missing | Closing statement | Partial work |
| --- | --- | --- | --- |
| T1 | Manifold Lorentzian geometry (C1) | A Lorentzian metric on a smooth manifold with its Levi-Civita connection and curvature; every chart of a globally hyperbolic spacetime inducing a coordinate spacetime with a Cauchy surface | Coordinate and global-coordinate geometry (M1): Christoffel, Riemann, Ricci, scalar and Einstein tensors, causal classification, covariant derivatives, a global-hyperbolicity predicate on manifold spacetimes proved for Minkowski and invariant under isometric transitions, a Cauchy surface carried by that predicate and preserved across transitions, and a Kruskal–Szekeres chart certified across the horizon |
| T2 | Analysis on the slice (C2) | $H^s(\Sigma)$ on a manifold with a chart-invariant norm, trace and embedding theorems for $s>5/2$, and a constraint operator whose solvability is an explicit hypothesis | One-dimensional and box Sobolev theory, derived spatial curvature and momentum derivative, Brill–Lindquist and Schwarzschild–de Sitter slices, flat FLRW data (M2), and the conformal-decomposition interface whose solution predicate states both constraint residuals as the hypothesis it receives (the plan's L0) |
| T3 | Reduced local existence (C3) | The wave-gauge reduction of the full Einstein equations, and local existence with same-gauge uniqueness for the resulting quasilinear symmetric hyperbolic system at $H^s$, $s>5/2$, from arbitrary smooth constraint data on a ball | Linearized box existence with arbitrary smooth profiles and superpositions; the nonlinear isotropic family at every spatial curvature, with same-gauge uniqueness (M3) |
| T4 | Gauge recovery and constraint propagation (C4) | A reduced solution satisfies the wave gauge and the full field equations, and the constraints propagate, at the regularity of T3 and with no symmetry assumption | Linearized gauge recovery; full recovery for isotropic data at every curvature from the reduced evolution equation; the Bianchi constraint split (M4) |
| T5 | Patching and maximality (C5) | Amalgamation of developments along isometric boundaries in four-dimensional Lorentzian signature, and a maximal development unique up to isometry | An abstract ordered-development model with maximal existence and uniqueness of the maximal one up to isometry, its interval instance, and the Eddington–Finkelstein–Schwarzschild exterior overlap (M5) |
| T6 | The composition (C6) | The Choquet–Bruhat–Geroch theorem with exactly the results of T1–T5 as hypotheses | Nothing: only the statement of the theorem and the interfaces between layers |

T6 cannot be attempted before T1–T5 have closed, and the third account says so:
until then the honest form is the conditional statement over hypotheses.

## 3. Physics left open inside the accounts

| Id | Missing | Closing statement | Where the partial work is |
| --- | --- | --- | --- |
| T20 | The evolution equations of a slicing | For a metric in adapted coordinates with unit lapse and vanishing shift, the Gauss–Codazzi decomposition: the four-dimensional Ricci tensor written through the spatial Ricci tensor, the extrinsic curvature and its time derivative, and the evolution equations for $h_{ij}$ and $K^i{}_j$ that follow | Nothing: four-dimensional curvature is computed for specified metrics only, never decomposed |
| T7 | An inhomogeneous development | A development of the conformally flat planar data, whose spatial geometry is neither flat nor homogeneous; the simplest case of T3 that is not homogeneous | The slice itself: its curvature, vanishing scalar curvature and constraint data are established, and the numerical pass checks them (account 2, Section 5). A development needs T20; until that exists this item cannot start |
| T8 | Field equations of the interior sphere | The Einstein tensor of the constant-density interior proved from the metric, and the metric and pressure derived from the field equations rather than taken as given; the density component is the scalar curvature $6/R_c^2$ of the constant-curvature slice, so that computation comes first, and the one existing template, the Schwarzschild–de Sitter slice, does not cover $f=1-r^2/R_c^2$. The proof is to be delivered as a single self-contained Lean file over upstream Physlib, duplicating whatever definitions and lemmas it needs, since it is a final artefact rather than a library module, kept in `proofs/` beside the library rather than inside it and checked with `lake env lean` | The junction is formalised: continuity of $g_{tt}$ and $g_{rr}$ at the surface, matching first derivative in $g_{tt}$, the kink proved in $g_{rr}$, $p(R_a)=0$, the central-pressure bound $\cos\chi_a>\tfrac13$, and the Schwarzschild relation between the mass and the surface angle. The areal-radius spatial metric and its inverse are recorded with the inverse relation proved, the four-dimensional interior metric and its inverse are recorded the same way, and all nine Christoffel symbols are proved in `proofs/InteriorSphereFieldEquations.lean`, the seven vanishing components and the interchange of the lower indices are recorded, and the Ricci tensor is contracted at $(\theta,\theta)$, where it evaluates to $R_{\theta\theta} = 2r^2/R_c^2 - r\,a\,A'/A$ with $a = 1-r^2/R_c^2$ and $A'/A = r/(2R_c^2\sqrt{a}\,A)$, and at $(t,t)$, where it is $3\sqrt{a}\,A/(2R_c^2)$, which is the perfect-fluid value $4\pi(\rho+3p)A^2$ once $4\pi\rho = 3/(2R_c^2)$ is inserted, and at $(r,r)$, where it is $2/(R_c^2 a) - 1/(2R_c^2 A\sqrt{a})$, that is $4\pi(\rho-p)/a$, and at $(\varphi,\varphi)$, where it comes out as $\sin^2\theta$ times the $(\theta,\theta)$ value, so that the spherical symmetry $R_{\varphi\varphi} = \sin^2\theta\,R_{\theta\theta}$ is proved and not assumed; the six remaining components $(t,r)$, $(t,\theta)$, $(t,\varphi)$, $(r,\theta)$, $(r,\varphi)$ and $(\theta,\varphi)$ vanish, so the source is diagonal; the trace is $6/R_c^2 - 3\sqrt{a}/(AR_c^2)$, and the Einstein tensor gives $G_{tt} = 3A^2/R_c^2$, the constant density $3/(8\pi R_c^2)$, and $G_{rr} = (\sqrt{a}/A - 1)/(R_c^2 a)$, the pressure, which vanishes at $r = Ra$; the tensor is reproduced numerically to $8.9\times10^{-8}$ against the closed form (account 1, Section 5); the field equations themselves are not formalised; the connection of the four-dimensional metric — the coordinate derivative of a component, the symbol as a function of the inverse metric and that derivative, and the nine nonvanishing values — is recorded in the library as `Gravitation.InteriorSphereConnection`; the angular components are $G_{\theta\theta} = $r^2(\sqrt{a}/A - 1)/R_c^2$ and $G_{\varphi\varphi} = \sin^2\theta\,G_{\theta\theta}$, which is $8\pi p r^2$ and $8\pi p r^2\sin^2\theta$ for the same pressure the radial component gives, so the angular field equation reproduces the pressure rather than assuming it; with $\rho = 3/(8\pi R_c^2)$ and $p = (\sqrt{a}/A - 1)/(8\pi R_c^2)$ and the four-velocity $u_t = -A$, all ten independent components satisfy $G_{ij} = 8\pi T_{ij}$ against the perfect-fluid stress-energy tensor, the six mixed ones with zero on both sides; the library now carries the whole connection — the nine values, the vanishing symbols and the interchange of the lower indices — in `Gravitation.InteriorSphereConnection`, and the Ricci tensor with all ten of its components in `Gravitation.InteriorSphereCurvature` — the four diagonal values proved there from the differentiated symbols and the first two derivatives of the lapse coefficient — and the Einstein tensor, its trace $6/R_c^2 - 3\sqrt{a}/(AR_c^2)$ and its four diagonal components, in `Gravitation.InteriorSphereEinstein`, and the field equations themselves — the density, the pressure, the four-velocity, the perfect-fluid stress-energy tensor and all ten components of $G = 8\pi T$ — in `Gravitation.InteriorSphereFieldEquations`, so that the whole interior computation now exists in the library as well as in the proof file |
| T9 | General constraint solving | A solution of the Hamiltonian and momentum constraints on a compact three-manifold: elliptic regularity with the Fredholm property and an a priori estimate, the conformal Killing operator and its adjoint built rather than supplied, a fixed point for the Lichnerowicz–York equation, and boundary conditions for asymptotically flat ends | The conformal split and the Sobolev interface are set out in *The Einstein Constraint Equations on Compact Three-Manifolds*; the constraints themselves are checked on explicit data only |
| T10 | The linearized reduction | A derivation of the linearized Einstein equations from a gauge choice at manifold level | The wave-gauge form and a transverse–traceless plane-wave instance are recorded as an interface (account 2, Section 4); the linearized Riemann, Ricci and Einstein tensors are proved invariant under linearized diffeomorphisms, with $-\tfrac12\Box_\eta\bar h_{\mu\nu}$ in Lorenz gauge and the Newtonian limit reducing to Poisson's equation (account 1, Section 6) |
| T11 | Global geodesics | Existence beyond a neighbourhood, and a maximal interval of definition | Local existence and uniqueness on a coordinate domain (account 2, Section 3) |
| T12 | Multi-chart gluing | An arbitrary atlas with compatible transitions, instead of the single exterior overlap | The Eddington–Finkelstein and Schwarzschild charts and their overlap, with a metric pullback identity (accounts 1 and 3) |
| T13 | Covariant differentiation on a manifold | A derivative operator intrinsic to a smooth manifold, so that conservation is a geometric statement rather than a coordinate identity | The covariant derivative, metric compatibility and both Bianchi identities are proved for any smooth coordinate metric in arbitrary dimension, with the contracted identity giving $\nabla^\mu G_{\mu\nu}=0$ and no normal-coordinate assumption (account 1, Section 7) |
| T24 | Curvature in the horizon-regular charts | The Riemann and scalar curvature of the Eddington–Finkelstein chart, and the Riemann, Ricci and scalar curvature of the Kruskal–Szekeres chart, proved from their own components rather than from Schwarzschild coordinates | The metric, its inverse and the coordinate Ricci tensor, including at $r=2M$, in the ingoing Eddington–Finkelstein chart, and the metric of the Kruskal–Szekeres chart with its nondegeneracy across the horizon; no curvature of the Kruskal–Szekeres chart is computed (account 1, Section 7) |
| T14 | Time evolution in the numerical pass | A check that integrates the reduced evolution forward and compares it with the closed-form development, instead of evaluating data that were never evolved | Every case runs on a lattice of three time slices, so the ADM data are checked at $t=0$ and at two later slices, and the Kasner case checks the evolution equations $\partial_th_{ij}+2K_{ij}=0$ and $\partial_tK^i{}_j-(\operatorname{tr}K)K^i{}_j=0$ directly (account 2, Section 6) |

T7 is the item most likely to be confused with T3. It is a special case, and it
is the honest next target: it removes homogeneity without requiring the general
constraint problem of T9. It is also blocked earlier than T3 is: T20, the
decomposition of the four-dimensional curvature along a slicing, is not
formalised, and T7 cannot start without it.

## 4. The modified theories

The standard is V1–V5 (account 4, Section 2) and the verdicts are in its Section
5. Every theory in the series is demoted today, and the items below are what a
promotion would require.

| Id | Missing | Closing statement | Where the partial work is |
| --- | --- | --- | --- |
| T15 | Field equations from actions | The STVG and TeVeS field equations derived from their actions, with the vector and scalar stress in the Einstein equation | — |
| T16 | Post-Newtonian limits | V2 for every theory that passes V1, computed through the formalised PPN dictionary rather than quoted | — |
| T17 | Stability | V3 with a continuum bracket: degrees of freedom counted and ghosts or gradient instabilities excluded or exhibited, beyond the finite models | — |
| T18 | Cosmology | V4 for the theories that survive T16 and T17: background equations and linear perturbations | — |
| T19 | The filter | V5 applied to the survivors, and the verdicts of account 4 rewritten to match | — |
| T25 | Screening in $f(R)$ | The chameleon mechanism instantiated for $f(R)$ gravity, so that the $\gamma=1/2$ prediction is shown to be hidden in dense regions rather than merely asserted | The mechanism itself: the density–mass–range chain, Yukawa suppression and the thin-shell parameter are formalised (account 4, Section 4.6); its $f(R)$ realisation is not |

T15–T19 use none of T1–T14, nor T20, and can proceed in parallel with them.

## 5. Limitations that are work items

The accounts are explicit about what the record cannot support. Some of those
limitations are themselves closable, and are items here rather than sentences.

| Id | Missing | Closing statement |
| --- | --- | --- |
| T21 | The magnetic Weyl part and the rotating frame curvature | The pass computes the magnetic part of the Weyl tensor, and the frame curvature of Kerr and Reissner–Nordström, not only their coordinate components; today the electric part is checked for the static cases and the frame Ricci only for the diagonal ones |
| T22 | Removal of the vendored copy | The `gravity` branch merged upstream, `gravitation/vendor/` deleted, the imports restored to `PhyslibAlpha.*`, and the whole check set passing on the merged revision |
| T23 | The survey | The counts and claims that `STATUS.md` attributes to other developments rechecked against those repositories, or marked as reported rather than verified |

T22 waits on a merge outside this repository. T21 and T23 can be worked on
at any time.

## 6. Order

1. **T3 at smooth data in a fixed gauge** (the third account's nearest target):
   the first layer whose statement is meaningful without any of the later ones.
2. **T20** next, since it is the only item that blocks T7 and it is a
   statement about the curvature the other four accounts already compute; then
   **T7**, as the first inhomogeneous instance of T3.
3. **T1 and T2** in parallel with the above; T4 and T5 need them, and T2 is
   where T9 lives.
4. **T8, T10, T11, T12, T13, T14, T24** as they become relevant to the layer being
   built; none of them blocks T3.
5. **T15–T19 and T25** independently of all of the above, and **T21 and T23**
   whenever the accounts they concern are being read; **T22** only after the
   branch merges.

No ordering makes the theorem nearer than it is. The list exists so that the
distance is a set of statements rather than a sentence.
