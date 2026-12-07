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
| T1 | Manifold Lorentzian geometry (C1) | A Lorentzian metric on a smooth manifold with its Levi-Civita connection and curvature; every chart of a globally hyperbolic spacetime inducing a coordinate spacetime with a Cauchy surface | Coordinate and global-coordinate geometry (M1): Christoffel, Riemann, Ricci, scalar and Einstein tensors, causal classification, covariant derivatives, a global-hyperbolicity predicate on manifold spacetimes proved for Minkowski and invariant under isometric transitions, a Cauchy surface carried by that predicate and preserved across transitions, and a Kruskal–Szekeres chart certified across the horizon. The chart-level Minkowski instance is certified on prove2me as the public target `GeneralRelativity.minkowskiCoordinateMetric_riemann` (`Proved`): every component of the coordinate Riemann tensor of the Minkowski metric vanishes — `minkowskiCoordinateMetric_riemann` in the vendored copy — so the flat case is checked at the level of the chart and not only through the manifold predicate |
| T2 | Analysis on the slice (C2) | $H^s(\Sigma)$ on a manifold with a chart-invariant norm, trace and embedding theorems for $s>5/2$, and a constraint operator whose solvability is an explicit hypothesis | One-dimensional and box Sobolev theory, derived spatial curvature and momentum derivative, Brill–Lindquist and Schwarzschild–de Sitter slices, flat FLRW data (M2), and the conformal-decomposition interface whose solution predicate states both constraint residuals as the hypothesis it receives (the plan's L0) |
| T3 | Reduced local existence (C3) | The wave-gauge reduction of the full Einstein equations, and local existence with same-gauge uniqueness for the resulting quasilinear symmetric hyperbolic system at $H^s$, $s>5/2$, from arbitrary smooth constraint data on a ball | Linearized box existence with arbitrary smooth profiles and superpositions; the nonlinear isotropic family at every spatial curvature, with same-gauge uniqueness (M3) |
| T4 | Gauge recovery and constraint propagation (C4) | A reduced solution satisfies the wave gauge and the full field equations, and the constraints propagate, at the regularity of T3 and with no symmetry assumption | Linearized gauge recovery; full recovery for isotropic data at every curvature from the reduced evolution equation; the Bianchi constraint split (M4) |
| T5 | Patching and maximality (C5) | Amalgamation of developments along isometric boundaries in four-dimensional Lorentzian signature, and a maximal development unique up to isometry | An abstract ordered-development model with maximal existence and uniqueness of the maximal one up to isometry, its interval instance, and the Eddington–Finkelstein–Schwarzschild exterior overlap (M5) |
| T6 | The composition (C6) | The Choquet–Bruhat–Geroch theorem with exactly the results of T1–T5 as hypotheses | Nothing: only the statement of the theorem and the interfaces between layers |

T6 cannot be attempted before T1–T5 have closed, and the third account says so:
until then the honest form is the conditional statement over hypotheses.

T20 has closed: for a metric in adapted coordinates with unit lapse and vanishing
shift, the Gauss relation, the Codazzi–Mainardi relation, all ten components of
the four-dimensional Ricci tensor written through the spatial Ricci tensor, the
extrinsic curvature and its time derivative, and the evolution equations for
$h_{ij}$ and $K_{ij}$ are proved, with the vacuum momentum constraint and the
vacuum trace of the evolution equation as corollaries, in
`Gravitation.AdaptedSlicing` and, self-contained, in
`Solutions/Sol_AdaptedSlicing_Decomposition.lean`; the Vulkan pass checks the same
identities on the six synchronous metrics of its suite, at $7\times10^{-8}$ or
better. The scalar curvature of a slicing, one of the two things the item did not
claim, has since been proved as well: `adaptedScalar_eq` gives
$^4R = {}^3R + (\operatorname{tr}K)^2 - K_{ij}K^{ij} - \partial_tK - h^{ij}\partial_tK_{ij}$
with both derivatives of the trace taken termwise, `adaptedScalar_eq_deriv` its
single-derivative form
$^4R = {}^3R + (\operatorname{tr}K)^2 + K_{ij}K^{ij} - 2\partial_tK$ from metric
compatibility, and the flat FLRW slicing is the instance: `flatFLRW_spatialScalar`
gives ${}^3R = 0$, `flatFLRW_extrinsicCurvatureMixed` gives
$K^i{}_j = -(a'/a)\delta^i_j$, `flatFLRW_traceDeriv_exp` gives $\partial_tK = 0$,
so `flatFLRW_adaptedScalar_at` evaluates the slicing $a = e^t$ at $^4R = 12$ for
$t = 0$. The Vulkan pass checks the same identity on its synchronous cases to
$2.3\times10^{-8}$. What is still open, and what no relation here covers, is
the general lapse and shift, which is item T26 below: every statement above
assumes unit lapse and vanishing shift, and of the general case the metric, its
inverse, the connection and the extrinsic curvature are recorded
(`Gravitation.GeneralSlicing`), while the curvature decomposition is not.


## 3. Physics left open inside the accounts

| Id | Missing | Closing statement | Where the partial work is |
| --- | --- | --- | --- |
| T7 | An inhomogeneous development | A development of the conformally flat planar data, whose spatial geometry is neither flat nor homogeneous; the simplest case of T3 that is not homogeneous | The slice itself: its curvature, vanishing scalar curvature and constraint data are established, and the numerical pass checks them (account 2, Section 5). A development needs T20, which now supplies the decomposition and the evolution equations in the synchronous gauge; what this item needs beyond it is the general lapse and shift (T26), so the synchronous-gauge development can be attempted while the general gauge waits |
| T8 | Field equations of the interior sphere | The junction is formalised: continuity of $g_{tt}$ and $g_{rr}$ at the surface, matching first derivative in $g_{tt}$, the kink proved in $g_{rr}$, $p(R_a)=0$, the central-pressure bound $\cos\chi_a>\tfrac13$ and the Schwarzschild relation between the mass and the surface angle. The areal spatial metric and the four-dimensional metric are recorded with their inverses. In `Solutions/Sol_InteriorSphere_FieldEquations.lean` the connection is computed in full (nine nonvanishing symbols, the vanishing ones, the interchange of the lower indices), the Ricci tensor is contracted at all ten components — $R_{\theta\theta} = 2r^2/R_c^2 - r a A'/A$, $R_{tt} = 3\sqrt{a}A/(2R_c^2)$, that is $4\pi(\rho+3p)A^2$, $R_{rr} = 2/(R_c^2a) - 1/(2R_c^2A\sqrt{a})$, that is $4\pi(\rho-p)/a$, and $R_{\varphi\varphi} = \sin^2\theta\,R_{\theta\theta}$ proved rather than assumed, with the six mixed components zero — the trace is $6/R_c^2 - 3\sqrt{a}/(AR_c^2)$, and the Einstein tensor gives $G_{tt} = 3A^2/R_c^2$, the constant density $3/(8\pi R_c^2)$, $G_{rr} = (\sqrt{a}/A - 1)/(R_c^2a)$ and $G_{\theta\theta} = r^2(\sqrt{a}/A - 1)/R_c^2$, $G_{\varphi\varphi} = \sin^2\theta\,G_{\theta\theta}$. With $\rho = 3/(8\pi R_c^2)$, $p = (\sqrt{a}/A - 1)/(8\pi R_c^2)$ and $u_t = -A$ defined from the metric, all ten independent components satisfy $G_{ij} = 8\pi T_{ij}$ against the perfect-fluid stress-energy tensor, so the pressure is read off the field equations rather than inserted; the angular equation reproduces the same pressure as the radial one, and the pressure satisfies $p' = -(\rho+p)A'/A$, so the two are related by conservation rather than independent; the pressure is positive throughout the interior whenever the sphere is not too compact, $9(1-R_a^2/R_c^2)>1$ — the central pressure is $\rho(1-A(0))/(3A(0))$ and this condition is exactly its positivity — and it decreases outward, $p'<0$. The stress-energy tensor is also raised with the inverse metric and its coordinate divergence built from the connection — `∂_μT^{μν} + Γ^μ_{μλ}T^{λν} + Γ^ν_{μλ}T^{μλ}`, the partial derivatives taken with physlib's `CoordinateCurvature.coordDeriv` — and proved to vanish at all four components: only the radial one carries content and there it is hydrostatic equilibrium. The Einstein tensor is raised with the same inverse metric and satisfies $G^{ij} = 8\pi T^{ij}$ at all sixteen index pairs; because that identity holds on a neighbourhood of a regular point and not merely at it, the coordinate divergence of the Einstein tensor inherits the vanishing of the divergence of the stress-energy tensor, so the contracted Bianchi identity $\nabla_\mu G^{\mu\nu} = 0$ is proved for the interior rather than assumed. Beyond this file the whole computation is in the library, as `Gravitation.InteriorSphereConnection` (74 declarations), `Gravitation.InteriorSphereCurvature` (40), `Gravitation.InteriorSphereEinstein` (8), `Gravitation.InteriorSphereFieldEquations` (24) and `Gravitation.InteriorSphereConservation` (34); the nine symbols are also proved once for a general static spherically symmetric metric in `Gravitation.SphericallySymmetricConnection` (21 declarations), of which the interior is the case `f = A²`, `h = 1 - r²/R_c²`, so the connection is not rederived for the Schwarzschild exterior. What is not formalised is the converse: that these are the only static, spherically symmetric perfect-fluid solutions of constant density, i.e. the derivation of the metric from the field equations. The tensor is reproduced numerically to $8.9\times10^{-8}$ against the closed form (account 1, Section 5). |
| T9 | General constraint solving | A solution of the Hamiltonian and momentum constraints on a compact three-manifold: elliptic regularity with the Fredholm property and an a priori estimate, the conformal Killing operator and its adjoint built rather than supplied, a fixed point for the Lichnerowicz–York equation, and boundary conditions for asymptotically flat ends | The conformal split and the Sobolev interface are set out in *The Einstein Constraint Equations on Compact Three-Manifolds*; the constraints themselves are checked on explicit data only |
| T10 | The linearized reduction | A derivation of the linearized Einstein equations from a gauge choice at manifold level | The wave-gauge form and a transverse–traceless plane-wave instance are recorded as an interface (account 2, Section 4); the linearized Riemann, Ricci and Einstein tensors are proved invariant under linearized diffeomorphisms, with $-\tfrac12\Box_\eta\bar h_{\mu\nu}$ in Lorenz gauge and the Newtonian limit reducing to Poisson's equation (account 1, Section 6) |
| T11 | Global geodesics | Existence beyond a neighbourhood, and a maximal interval of definition | Local existence and uniqueness on a coordinate domain (account 2, Section 3) |
| T12 | Multi-chart gluing | An arbitrary atlas with compatible transitions, instead of the single exterior overlap | The Eddington–Finkelstein and Schwarzschild charts and their overlap, with a metric pullback identity (accounts 1 and 3) |
| T13 | Covariant differentiation on a manifold | A derivative operator intrinsic to a smooth manifold, so that conservation is a geometric statement rather than a coordinate identity | The covariant derivative, metric compatibility and both Bianchi identities are proved for any smooth coordinate metric in arbitrary dimension, with the contracted identity giving $\nabla^\mu G_{\mu\nu}=0$ and no normal-coordinate assumption (account 1, Section 7) |
| T24 | Curvature in the horizon-regular charts | The Riemann and scalar curvature of the Eddington–Finkelstein chart, and the Riemann, Ricci and scalar curvature of the Kruskal–Szekeres chart, proved from their own components rather than from Schwarzschild coordinates | The metric, its inverse and the coordinate Ricci tensor, including at $r=2M$, in the ingoing Eddington–Finkelstein chart, and the metric of the Kruskal–Szekeres chart with its nondegeneracy across the horizon; no curvature of the Kruskal–Szekeres chart is computed (account 1, Section 7) |
| T14 | Time evolution in the numerical pass | A check that integrates the reduced evolution forward and compares it with the closed-form development, instead of evaluating data that were never evolved | Every case runs on a lattice of three time slices, so the ADM data are checked at $t=0$ and at two later slices, and the Kasner case checks the evolution equations $\partial_th_{ij}+2K_{ij}=0$ and $\partial_tK^i{}_j-(\operatorname{tr}K)K^i{}_j=0$ directly (account 2, Section 6) |
| T26 | The general lapse and shift | The connection, the extrinsic curvature and the curvature decomposition of a slicing with arbitrary lapse $N$ and shift $\beta^i$: $K_{ij} = -(2N)^{-1}(\partial_th_{ij} - D_i\beta_j - D_j\beta_i)$ and the Gauss, Codazzi–Mainardi and scalar relations with the lapse and shift terms restored, so that the evolution equations hold in any gauge | The metric $g_{tt} = -N^2 + \beta_i\beta^i$, $g_{ti} = \beta_i$, $g_{ij} = h_{ij}$ and its inverse $g^{tt} = -1/N^2$, $g^{ti} = \beta^i/N^2$, $g^{ij} = h^{ij} - \beta^i\beta^j/N^2$ are formalised, with the inverse checked pointwise (`Gravitation.GeneralSlicing`: `slicedMetric`, `slicedInv`, `slicedMetric_inverse`), the adapted slicing is proved to be the case $N = 1$, $\beta = 0$ (`slicedMetric_adapted`, `slicedInv_adapted`), and the mixed symbol and the extrinsic curvature are computed: $\Gamma^t{}_{ij} = (2N^2)^{-1}(\partial_th_{ij} - \partial_i\beta_j - \partial_j\beta_i + \beta^m(\partial_ih_{jm} + \partial_jh_{im} - \partial_mh_{ij}))$ (`slicedChristoffel_0_spatial_spatial`), $K_{ij} = -(2N)^{-1}(\partial_th_{ij} - (\mathcal{L}_\beta h)_{ij})$ with $K_{ij} = -N\Gamma^t{}_{ij}$ (`slicedExtrinsicCurvature`, `slicedExtrinsicCurvature_eq`), reducing to $-\tfrac12\partial_th_{ij}$ for unit lapse and vanishing shift and symmetric for symmetric $h$ (`slicedExtrinsicCurvature_adapted`, `slicedExtrinsicCurvature_comm`); the unit normal of the slices, $n^t = 1/N$ and $n^i = -\beta^i/N$, with its covector $n_t = -N$, $n_i = 0$, is recorded and proved to have norm $-1$ (`slicedNormalUp`, `slicedNormalDown`, `slicedMetric_mul_normalUp`, `slicedNormal_unit`), and the spatial symbols are related to those of the induced metric by the shift and the extrinsic curvature, $\Gamma^k{}_{ij} = {}^{3}\Gamma^k{}_{ij} + (\beta^k/N)K_{ij}$ (`slicedChristoffel_spatial`), both reducing to the adapted symbols for unit lapse and vanishing shift (`slicedChristoffel_0_spatial_spatial_adapted`, `slicedChristoffel_spatial_adapted`). The chart derivative now has its sum, difference, product and finite-sum rules (`chartDeriv_add`, `chartDeriv_sub`, `chartDeriv_mul`, `chartDeriv_sum`), and the derivative of the squared shift, which the time symbols need, is expanded with them (`shiftNormSq`, `chartDeriv_shiftNormSq`), and the first time symbol is computed, $\Gamma^t{}_{ti} = (2N^2)^{-1}(2N\partial_iN - \partial_i(\beta^2) + \beta^m(\partial_th_{im} + \partial_i\beta_m - \partial_m\beta_i))$ (`chartDeriv_slicedMetric_00`, `slicedChristoffel_0_0_spatial`), and so is $\Gamma^t{}_{tt} = (2N^2)^{-1}(2N\partial_tN - \partial_t(\beta^2) + \beta^m(2\partial_t\beta_m + 2N\partial_mN - \partial_m(\beta^2)))$ (`slicedChristoffel_0_0_0`), and so is $\Gamma^k{}_{ti} = (2N^2)^{-1}\beta^k(-2N\partial_iN + \partial_i(\beta^2)) + \tfrac12(h^{km} - \beta^k\beta^m/N^2)(\partial_th_{im} + \partial_i\beta_m - \partial_m\beta_i)$ (`slicedChristoffel_spatial_0_spatial`) and $\Gamma^k{}_{tt} = (2N^2)^{-1}\beta^k(-2N\partial_tN + \partial_t(\beta^2)) + \tfrac12(h^{km} - \beta^k\beta^m/N^2)(2\partial_t\beta_m + 2N\partial_mN - \partial_m(\beta^2))$ (`slicedChristoffel_spatial_0_0`), the latter three cross-checked numerically against direct Christoffel computations on a random slicing, so that every symbol of the general slicing is now known. Each time symbol is also reduced back to the adapted case for unit lapse and vanishing shift — $\Gamma^t{}_{tt}$, $\Gamma^t{}_{ti}$ and $\Gamma^k{}_{tt}$ vanish and $\Gamma^k{}_{ti} = \tfrac12h^{km}\partial_th_{im}$ (`slicedChristoffel_0_0_0_adapted`, `slicedChristoffel_0_0_spatial_adapted`, `slicedChristoffel_spatial_0_0_adapted`, `slicedChristoffel_spatial_0_spatial_adapted`), which ties the four formulas to the adapted symbols, and the spatial block of the lowered symbol is shown to be the intrinsic one, $\sum_\mu g_{a\mu}\Gamma^\mu{}_{lb} = \sum_m h_{am}{}^3\Gamma^m{}_{lb}$ (`sum_slicedMetric_mul_slicedChristoffel_spatial`), the cancellation of the shift that lets the Gauss relation carry no lapse or shift terms. The Riemann tensor of the slice is recorded with its upper index lowered, $^4R_{abcd} = \sum_\mu g_{a\mu}{}^4R^\mu{}_{bcd}$ (`slicedRiemannLower`), the component the Gauss relation constrains because the mixed one is raised with $g^{am} = h^{am} - \beta^a\beta^m/N^2$; it is antisymmetric in its last two indices (`slicedRiemannLower_antisymm`) and reduces to the lowered Riemann tensor of the adapted metric for unit lapse and vanishing shift (`slicedRiemannLower_adapted`). The contraction that ties the two index positions is proved, $\sum_m h_{am}K^m{}_c = K_{ac}$ (`sum_h_mul_extrinsicCurvatureMixed`), and with it the Gauss relation in lowered form for unit lapse and vanishing shift, $^4R_{abcd} = {}^3R_{abcd} + K_{ac}K_{bd} - K_{ad}K_{bc}$ (`slicedRiemannLower_spatial_adapted`). The chart derivatives the curvature computation needs are added, $\partial_\mu\Gamma^t{}_{ij} = \partial_\mu(-K_{ij}/N)$ and $\partial_\mu\Gamma^k{}_{ij} = \partial_\mu({}^3\Gamma^k{}_{ij} + (\beta^k/N)K_{ij})$ (`chartDeriv_slicedChristoffel_0_spatial_spatial`, `chartDeriv_slicedChristoffel_spatial_spatial`); these carry the $\partial K$ terms that cancel when the Gauss relation is lowered, and the chart calculus is completed with the quotient rule (`chartDeriv_div`), which those quotients need, and the two mixed symbols are known with a general lapse and vanishing shift, $\Gamma^t{}_{ij} = -K_{ij}/N$ and $\Gamma^k{}_{ti} = -N K^k{}_i$ (`slicedChristoffel_0_spatial_spatial_lapse`, `slicedChristoffel_spatial_0_spatial_lapse`, with `slicedChristoffel_spatial_0_spatial_lapse_value` recording $\Gamma^k{}_{ti} = \tfrac12 h^{km}\partial_th_{im}$), which are the two factors of the quadratic terms of the Gauss relation. The raised extrinsic curvature is recorded, $K^k{}_i = \sum_m h^{km}K_{mi}$ (`slicedExtrinsicCurvatureMixed`), with its contraction $\sum_m h_{am}K^m{}_c = K_{ac}$ (`sum_h_mul_slicedExtrinsicCurvatureMixed`), and the metric and symbols of a slicing are shown symmetric in their lower indices (`slicedMetric_symm`, `slicedChristoffel_symm_lower`), which the assembly reorders the symbols with. With them the curvature decomposition is proved for a general lapse and vanishing shift: the all-spatial component of the four-dimensional Riemann tensor is $^4R^m{}_{bcd} = {}^3R^m{}_{bcd} + K^m{}_cK_{bd} - K^m{}_dK_{bc}$ (`slicedRiemann_spatial_lapse`), and lowered against the induced metric it is the Gauss relation $^4R_{abcd} = {}^3R_{abcd} + K_{ac}K_{bd} - K_{ad}K_{bc}$ (`slicedRiemannLower_spatial_lapse`), the lapse entering only through $K$ and $h$. Contracting the spatial part of the Gauss relation gives $\sum_a {}^4R^a{}_{iaj} = {}^3R_{ij} + K K_{ij} - K^m{}_j K_{im}$ (`sum_slicedRiemann_spatial_lapse`), the remaining contribution to the spatial Ricci components being the mixed component $^4R^0{}_{i0j}$. With the shift still zero the time symbols are logarithmic derivatives of the lapse, $\Gamma^t{}_{tt} = \partial_t N/N$ (`slicedChristoffel_0_0_0_lapse`) and $\Gamma^t{}_{ti} = \partial_i N/N$ (`slicedChristoffel_0_0_spatial_lapse`), so the mixed component carries $\partial\partial N$ rather than $\partial N$ alone. That component is now proved (`slicedRiemann_0_spatial_0_spatial_lapse`): after establishing the symmetry of the symbols in their lower pair (`slicedChristoffel_symm`), $^4R^t{}_{itj}$ is $-\partial_t(K_{ji}/N) - \partial_j(\partial_i N/N) + (\partial_t N/N)(-K_{ji}/N) + (\partial_m N/N){}^3\Gamma^m{}_{ji} - (\partial_j N/N)(\partial_i N/N) - K_{jm}K^m{}_i$, the $\partial\partial N$ terms requiring differentiability of the lapse along each coordinate. Adding this to the contraction of the Gauss relation, and identifying the two contractions of $K$ with its mixed form (`slicedExtrinsicCurvature_contract_swap`), gives the spatial Ricci components for a general lapse: $^4R_{ij} = {}^3R_{ij} - \partial_t(K_{ji}/N) - \partial_j(\partial_i N/N) + (\partial_t N/N)(-K_{ji}/N) + (\partial_m N/N){}^3\Gamma^m{}_{ji} - (\partial_j N/N)(\partial_i N/N) + K K_{ij} - 2K_{jm}K^m{}_i$ (`slicedRicci_spatial_lapse`), built on the Ricci tensor `slicedRicci` of a slicing. The time-time ingredients are also in place: the purely temporal Riemann component already vanishes for any shift (`slicedRiemann_0_0_0_0`), and with vanishing shift the time-time symbol with a spatial upper index is the raised lapse gradient $\Gamma^k{}_{tt} = N h^{km}\partial_m N$ (`slicedChristoffel_spatial_0_0_lapse`), so $^4R_{tt}$ carries the Laplacian of the lapse. That component is now proved: $^4R^m{}_{tmt}$ is $\partial_m(N h^{mk}\partial_k N)$, the time derivative of the mixed curvature and the gradient and quadratic terms (`slicedRiemann_spatial_0_spatial_0_lapse`), and the time-time Ricci component $^4R_{tt}$ is the corresponding sum (`slicedRicci_0_0_lapse`); the time derivative of the lapse cancels when the $\Gamma^t{}_{tt}$ terms are added. What is not computed is the curvature decomposition in the general gauge |

T7 is the item most likely to be confused with T3. It is a special case, and it
is the honest next target: it removes homogeneity without requiring the general
constraint problem of T9. It is also blocked earlier than T3 is: it needs the
decomposition of the four-dimensional curvature along a slicing, which T20
supplies only for unit lapse and vanishing shift. That is the gauge in which the
planar data are written, so a synchronous-gauge development is no longer blocked;
what remains beyond it is the general lapse and shift.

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
| T21 | The magnetic Weyl part and the rotating frame curvature | The pass computes the magnetic part of the Weyl tensor, and the frame curvature of Kerr and Reissner–Nordström, not only their coordinate components; today the electric part is checked for the static cases, the frame Ricci for the diagonal ones including the charged case, the magnetic part is emitted in the orthonormal frame and vanishes on the diagonal family, and Kerr carries its own orthonormal frame, with `E·E − B·B = C²/8` and the closed form of `Ψ₂ = −M/(r − i a cos θ)³` checked there. Four of the coordinate statements behind that arc are certified as public prove2me targets, all `Proved`: Schwarzschild.SchwarzschildSpacetime.ricci_flat_and_kretschmann (Ricci flatness together with $K = 48M^2/r^6$), SchwarzschildDeSitter.SchwarzschildDeSitterSpacetime.ricciTensor_eq ($R_{jk} = \Lambda g_{jk}$ on the regular chart), ReissnerNordstrom.ReissnerNordstromSpacetime.einsteinTensor_eq_maxwell ($G = 8\pi$ times the Maxwell stress-energy) and Kerr.KerrSpacetime.ricciTensor_eq_zero (Ricci flatness in Boyer–Lindquist coordinates). In the vendored copy these are `SchwarzschildCurvature.lean` and `ElectricWeyl.lean` for the Schwarzschild pair (with `Gravitation.KretschmannTotal.kretschmann_scalar_total` for $r = 0$), `SchwarzschildDeSitterCurvature.lean` for `ricciTensor_eq`, `ReissnerNordstrom/Basic.lean` for `einsteinTensor_eq_maxwell` and `Kerr/KerrCurvature.lean` for `ricciTensor_eq_zero` |
| T22 | Removal of the vendored copy | The `gravity` branch merged upstream, `gravitation/vendor/` deleted, the imports restored to `PhyslibAlpha.*`, and the whole check set passing on the merged revision. The Riemann tensor split has merged (upstream `2435b1b5`, PR #2259) and the branch carries it after `f99c9405`; the Ricci tensor and scalar split is open upstream as PR #2282, on a branch taken from `master` rather than from `gravity`, so it is not in the branch while it is under review; the initial-data, Kerr, linearized and modified-theory subtrees have not |
| T23 | The survey | The counts and claims that `STATUS.md` attributes to other developments rechecked against those repositories, or marked as reported rather than verified |

T22 waits on merges outside this repository: the branch was re-vendored at
`f99c9405` to pick up the merged Riemann tensor, but removing `vendor/` needs
the branch-only subtrees merged too. The Ricci tensor and scalar are the next
such split: they are developed on a branch taken from `master` (PR #2282), not
on `gravity`, so neither the branch nor the vendored copy carries them while
the split is under review. Once it merges, `gravity` merges `master` and this
copy follows at that merge commit. T21 and T23 can be worked on at any time.

There is no conservation gap on the cosmological side. The solution structure
carries only the two Friedmann equations, and the continuity equation is derived
from them in the upstream FLRW development
(Physlib/Cosmology/FLRW/MatterContent.lean); the vendored copy carries the same
derivation. The interior arrives at the same statement from the Christoffel
table, as `Gravitation.InteriorSphereConservation` records. An earlier T25 entry
assumed the continuity equation was a field of the structure and has been
withdrawn.

## 6. Order

1. **T3 at smooth data in a fixed gauge** (the third account's nearest target):
   the first layer whose statement is meaningful without any of the later ones.
2. **T7** next, now that T20 — the only item that blocked it — is closed, as the
   first inhomogeneous instance of T3.
3. **T1 and T2** in parallel with the above; T4 and T5 need them, and T2 is
   where T9 lives.
4. **T8, T10, T11, T12, T13, T14, T24** as they become relevant to the layer being
   built; none of them blocks T3.
5. **T15–T19** independently of all of the above, and **T21 and T23**
   whenever the accounts they concern are being read; **T22** only after the
   branch merges.

No ordering makes the theorem nearer than it is. The list exists so that
the distance is a set of statements rather than a sentence.

## 7. The open targets on prove2me

The series publishes targets on prove2me, and the platform also carries targets
written by others whose statements concern our objects. Of those, six are still
`Open` while every target in our own namespaces (`GeneralRelativity.*`) is
`Proved`; they are items here because their closing statements are statements we
would have to prove anyway, and two of them have our definitions on the
right-hand side. None of them enters the dependency order of Section 6.

| Id | Target on prove2me | Closing statement | Relation to this list |
| --- | --- | --- | --- |
| T27 | KerrBL.ricciOf_eq_physlib_boyer_lindquist_ricci | An independent Boyer–Lindquist implementation of Kerr, with its own metric `gKerr M a` and inverse `giKerr M a`, computes the same Ricci tensor as ours: $\operatorname{ricciOf}(g) = (\texttt{KerrSpacetime.mk}\ M\ a).\texttt{toCoordinateMetric.ricciTensor}$ at every regular point | Cross-implementation agreement for the Kerr curvature of T21, which records only our own components. The comparison is proved on the regular chart: the two metric arrays and their closed-form inverses agree entrywise (the $(\varphi,\varphi)$ entries through the axial-factor identity), agree therefore on a neighbourhood, and so have the same coordinate derivatives; the two Christoffel tables differ only in the order of their lower indices, both being symmetric in them, so the two Ricci contractions are the same sum. Submitted and accepted on prove2me (submission `dae5e2cc`), artefact `Solutions/Sol_Kerr_Boyer_Lindquist_Ricci_Agreement.lean` |
| T28 | StrongCosmicCensorship.schwarzschild_interior_coordinate_frame_contraction | On the interior chart $\{0 < r < 2M,\ 0 < \theta < \pi\}$, the coordinate Kretschmann scalar of the Schwarzschild metric equals the frame sum of squares of `SchwarzschildSpacetime.frameRiemann` at $r = x_1$ | The nearest of the six: T21 records the frame value $48M^2/r^6$ and `Gravitation.KretschmannTotal` removes its $r \neq 0$ hypothesis, so what is missing is the coordinate side of the identity. A local Prove2me workspace now mirrors the target's preamble (seven definition modules) and its statement in the platform's own environment, and the coordinate calculus that the left-hand side needs — the directional-derivative identity for a function of one coordinate, the diagonal inverse of the chart, the derivatives of the four metric entries along the coordinate directions, the derivatives of the table entries themselves, all six independent Riemann components, and the corresponding lowered components on the diagonal chart — is checked there, and the identity itself is now proved there: the diagonal collapse of the $4^8$-term contraction, the six mirrored components, the twelve surviving ordered-pair terms, their evaluation to $48M^2/r^6$ and the matching frame sum of squares, with no `sorry` and with `propext`, `Classical.choice` and `Quot.sound` as the only axioms; the proof is submitted and accepted on prove2me (submission `af516ec7`), and the artefact is `Solutions/Sol_Schwarzschild_Interior_Coordinate_Frame_Contraction.lean` |
| T29 | EinsteinFieldEquations.stress_energy_divergence_free | On a chart with a symmetric nondegenerate $C^4$ metric, $\kappa \neq 0$ and $G + \Lambda g = \kappa T$ everywhere, the coordinate divergence of $T$ vanishes at every point | The general form of the conservation that T8 proves for the constant-density interior from the Christoffel table. The target's preamble names a definition bundle that cannot be imported (the name is taken, the module is not retrievable), so the statement was re-issued under fresh names on our own definition module efe_chart_curvature, with the contracted Bianchi identity and metric compatibility carried over from the repository's tensor layer; the re-issued statement, EinsteinFieldEquations.stress_energy_divergence_free_chart, is proved there with no `sorry` and is accepted on the platform |
| T30 | WeakCosmicCensorship.choquet_bruhat_geroch | The Choquet–Bruhat–Geroch statement: every asymptotically flat initial data set has a maximal development, unique up to a smooth isometry fixing the initial slice | The same statement as T6, held by another development with its own initial-data and development predicates |
| T31 | WeakCosmicCensorship.gauss_codazzi_constraints | Every development of a pair $(h, k)$ satisfies the Hamiltonian and the momentum constraint | The constraint side of T2 and the Gauss–Codazzi content of T26, in a chart-level development predicate rather than a slicing. The Gauss formula is proved in the workspace and a smooth cofactor normal is built there, but the development pins its unit normal only pointwise, which leaves the second fundamental form determined only up to a pointwise sign and the momentum constraint underivable; the target needs a corrected development and a fresh name, as T29 did. That has now been done: `Definitions/Def_WCC_SmoothDevelopment.lean` carries the unit normal as a smooth field of the structure instead of a pointwise existential, and the constraint statement is re-issued over it as `WeakCosmicCensorship.gauss_codazzi_constraints_smooth`, published as an open target (theorem id `406e1c4e`). The proof is what remains. The geometric content that proof needs is now published on its own as `prove2me:WeakCosmicCensorship.gauss_curvature_lowered_c3` (the form at `ContDiffAt ℝ 3`; the earlier `ContDiffAt ℝ 2` form `0283a848` and the statement with the first index up, `5c79da5f`, are both deprecated as false), with statement `Theorems/Thm_WeakCosmicCensorship_gauss_curvature_lowered_c3.lean`: the ambient Riemann tensor contracted with the slice frame equals $^3R_{abcd} + k_{ac}k_{bd} - k_{ad}k_{bc}$. Its flat-ambient case is proved in the workspace (`T31Flat.lean`): for a constant metric the chart derivatives vanish, hence so do the Christoffel symbols, the Riemann tensor, its lowering, and the ambient side of the equation. The sign of the quadratic term was checked against the exact formulas rather than recalled: on a tilted slice of Schwarzschild at $r = 3M$ the equation holds in all $81$ index combinations with the $+$ sign, and its double contraction reproduces $^3R = k_{ab}k^{ab} - (\operatorname{tr} k)^2$ exactly. The Codazzi-Mainardi half is published the same way as `WeakCosmicCensorship.codazzi` (theorem id `bf4f9519`, statement `Theorems/Thm_WeakCosmicCensorship_codazzi.lean`): $R_{ABCD}\partial_a\iota^A\partial_b\iota^B\partial_c\iota^C n^D = D_a k_{bc} - D_b k_{ac}$. Its sign could not be fixed on a Schwarzschild slice, where every one of the 27 components vanishes together with the antisymmetrised derivative of $k$ (the slice's second fundamental form is a Codazzi tensor there); it was settled instead on the vacuum pp-wave $H = x^2 - y^2$, where four components of $R_{abc}{}^n$ are nonzero and the identity holds symbolically in all 27 index combinations with the plus sign. **Correction.** The Gauss target was first published with the intrinsic term carrying its first index up (`riemann3 ... a b c d`), which makes both sides of different index type and the identity false: on a tilted Schwarzschild slice at $r = 3M$ the lowered ambient side matches the lowered intrinsic side plus the quadratic term exactly ($4.765503$) while the upper-index version gives $0.555975$. That target (`5c79da5f`) is deprecated, and the corrected statement is published as `WeakCosmicCensorship.gauss_curvature_lowered` (theorem id `0283a848`), in which the intrinsic term is $h_{ae}{}^3R^e{}_{bcd}$; the Hamiltonian assembly uses the corrected form. The affine statement in `T31Affine.lean` now uses the same lowered form, and an audit of the other published targets found no equivalent defect: the Codazzi identity was checked symbolically on the vacuum pp-wave with all four ambient indices lowered and the normal index up, matching the derivative of the lowered second fundamental form; the Bianchi identity is proved in Lean for the upper tensor with its first index fixed; the smooth-constraint target involves no free curvature indices at all. The four-dimensional mixed-partial commutation has since been proved (`pd_pd_comm` in `T31PdComm4.lean`, from `IsSymmSndFDerivAt`), which removes the first prerequisite of the `∂Γ` expansion needed for antisymmetry in the first pair. ### T31 decomposed into six published obligations

`WeakCosmicCensorship.gauss_codazzi_constraints_smooth` (`4061c4e`) is not one statement but an
assembly. Each of its six inputs is now a published target of its own, so that a proof of any one of
them is a proof in its own right rather than a step buried inside an unprovable whole. All six are
open: publishing a target states it, it does not prove it.  Four of the six have since been proved
-- the first-pair antisymmetry (`f0763e57`), the scalar contraction (`003512fb`), the trace identity
in its corrected form (`d579d2e5`, the earlier `d35af1ab` being deprecated) and the vacuum
contractions (`ea0d4d3f`) -- so what the assembly still waits on is the $C^3$ Gauss identity and
Codazzi, which are rows 1 and 2.

| # | target | id | status | checked before publication |
| - | ------ | -- | ------ | -------------------------- |
| 1 | `WeakCosmicCensorship.gauss_curvature_lowered_c3` | `dc075b66` | open | lowered identity holds exactly on a tilted Schwarzschild slice, at two tilts, with the third jet of the immersion shown to drop out; the superseded `ContDiffAt ℝ 2` form `0283a848` is **deprecated** as under-hypothesised (see below), and the version with the first index up does not hold at all |
| 2 | `WeakCosmicCensorship.codazzi` | `bf4f9519` | open | symbolic on the vacuum pp-wave, all four ambient indices lowered, normal index up |
| 3 | `WeakCosmicCensorship.riemannLower_antisymm_first_c2` | `f0763e57` | **proved** | all 256 index combinations symbolic on Schwarzschild at $r=3$, $\theta=1$; the two earlier statements of it (`5c5c7315`, symmetric only at the point, and `93c226af`/`97d9979e`, symmetric as a field but with no differentiability) are deprecated as false, see the correction below |
| 4 | `WeakCosmicCensorship.scalar_contraction_lowered3` | `003512fb` | **proved** | symbolic on a non-diagonal symmetric metric field at one point |
| 5 | `WeakCosmicCensorship.trace_derivative3` | `d35af1ab` | **deprecated**, superseded by `d579d2e5` | symbolic for all three directions on the same metric field, but the symmetry hypothesis is too weak; the corrected statement is `trace_derivative3_symm`, proved |
| 6 | `WeakCosmicCensorship.einstein_vacuum_contractions` | `ea0d4d3f` | **proved** | symbolic on the vacuum pp-wave, Ricci exactly zero |

### The lowered Gauss target takes one derivative too few

`gauss_curvature_lowered` (`0283a848`) assumes `ContDiffAt ℝ 2 ι x`, and at that regularity its
right-hand side is not the one the identity needs.  The ambient side depends only on the first
derivative of `ι` at `x` -- the pulled-back ambient Riemann tensor is $R_{ABCD}(\iota x)$ contracted
with the four Jacobian columns -- whereas the slice side is `riemann3` of the induced metric, whose
two derivative terms are `pd3` of the slice Christoffel symbols.  Those symbols are differentiable
at `x` only when the second derivatives of `ι` are, and `ContDiffAt 2` does not give that: the
induced metric is then $C^1$, so $\partial h$ can have a kink at `x`.  There Lean's `pd3` is the
junk value `0`, while the derivative it drops is not zero.

The check is `scripts/checks/check_gauss_lowered_c3.py`.  On the flat ambient metric it takes the
slice $\iota(y) = (f(y), y_1, y_2, y_3)$ with $f = \tfrac12 y_1 + \tfrac12|y|^2 + \tfrac12 y_1^2|y_1|$,
which is $C^2$ and not $C^3$ at the origin: the one-sided derivatives of $\partial_1 h_{11}$ there
are $1.0$ and $-5.0$, so the symbol table has no derivative at the point, while the two-jet of
$\iota$ is that of the smooth $f_0 = \tfrac12 y_1 + \tfrac12|y|^2$.  At the origin the ambient Riemann
tensor pulled back is $0$, and the right-hand side built from the true derivative of the symbols is
$0$ to $4.4\cdot10^{-16}$ -- which is Gauss's equation, and also fixes the sign of the quadratic
term -- but the published right-hand side, with the two `pd3` terms at their junk value, is $5/3$.
The target is therefore not provable from its hypotheses.  It has been deprecated on the platform,
following the `trace_derivative3` precedent (`d35af1ab`), and the corrected statement is published
under its own name as `WeakCosmicCensorship.gauss_curvature_lowered_c3` (theorem id `dc075b66`,
published from job `5800711d`),
with statement `Theorems/Thm_WeakCosmicCensorship_gauss_curvature_lowered_c3.lean` and the old file
carrying a `DEPRECATED` header.  The corrected hypothesis is `ContDiffAt ℝ 3 ι x`, which makes the
induced metric `C²` and so the slice Christoffel symbols differentiable at `x`; the new lemma
`pd3_christoffel3` factors the derivative through exactly that hypothesis.

The same computation answers the two follow-ups this list carried.  At that point both ambient
halves vanish, since the ambient metric is constant, while the slice derivative half is $5/3$ and
the slice quadratic half is $1/3$, with $K_{ac}K_{bd} - K_{ad}K_{bc}$ equal to $4/3$: no half of the
identity holds on its own, so the proposed decomposition into "identify the $\partial\Gamma$ parts,
then the $\Gamma\Gamma$ parts" is not available, and the $\partial\Gamma$ parts cannot be matched by
a chain rule.  The identity closes only in the assembled form of
`riemann_pullback_eq_connD_values`, where the correction is carried by `Wmat`; the third-derivative
terms of the slice half have to cancel inside `riemann3` itself, which is what the symmetry of mixed
partials -- hence $C^3$ -- supplies.

The identity itself is now checked where the ambient metric is not flat.
`scripts/checks/check_gauss_identity_schwarzschild.py` computes both sides in exact rational and
trigonometric arithmetic on the tilted slice $t=\tau$, $r = 3M + \beta\tau + \gamma\tau^3/6$ of
Schwarzschild through $r = 3M$, at $\beta = \tfrac12$ and $\beta = 1$: at $\tau=0$, $\theta=\pi/2$
the residual is $0$ in all $81$ index combinations, with $\max|\text{ambient side}| =
\max|\text{RHS}| = 6$, and at $\beta=\tfrac12$ an intrinsic term of $3.6$ against
$K_{ac}K_{bd} - K_{ad}K_{bc} = 2.4$.  Exchanging the two quadratic terms breaks the equality by $4.8$
and $0.75$, so the sign is the $+$ of the statement; the ambient Ricci tensor vanishes and its
Kretschmann scalar is $48M^2/r^6$ to the last digit, which validates the Christoffel table and the
Riemann assembly the check is built on.

That script also settles what the third derivative is for.  A third configuration repeats
$\beta=\tfrac12$ with $\gamma = 3$ -- the same two-jet at $\tau=0$, since $\partial_\tau^2 r =
\gamma\tau$ vanishes there, and $\partial_\tau^3 r = 3 \neq 0$ -- and reports the same ambient side,
the same intrinsic term, the same $K\wedge K$ and the same vanishing residual.  The third derivatives
of the immersion therefore drop out of $\sum_e h_{ae}R^3{}^e{}_{bcd}$: in the derivative part of
`riemann3` the $\partial^3\iota$ terms of $\partial_c\partial_d h_{eb}$ cancel between the two
Christoffel derivatives because they are symmetric in that pair, and the ones carried by
$\partial_c\partial_b h_{de}$ and $\partial_c\partial_e h_{db}$ cancel only when the third partials
are symmetric in all three indices.  At $C^3$ they are, by Schwarz's theorem; that is what the
corrected hypothesis buys, and it is why the identity relates two-jets although both of its sides
are written with `pd3`.

The proof of the corrected statement has its first piece.  Gauss at $C^3$ is proved by
differentiating the Gauss formula $\mathrm{connD} = \Gamma^3 J + K n$ once more, and that needs the
Weingarten equation $\nabla n = K\cdot J$, which follows from differentiating the two orthogonality
relations of the normal.  The sign is plus because the second fundamental form here is minus the
normal projection of $\nabla J$: $K_{cb} = -\langle\nabla_c J_b, n\rangle$, so
$\langle\nabla_c n, J_b\rangle = -\langle n, \nabla_c J_b\rangle = K_{cb}$.  Those derivatives are the lemmas of `Weingarten.lean`:
`pd3_gip_expand` and `pd3_gip_jac_expand` expand the derivatives of $g(n,n)$ and $g(n,J_b)$ along
the slice into the derivative of the metric composed with the immersion and the derivatives of the
two vectors, and `pd3_gip_normal_eq_zero` and `pd3_gip_jac_eq_zero` are the vanishing they give under
$g(n,n)=-1$ and orthogonality.

The step that turns those two scalar relations into the covariant derivatives is metric
compatibility in the slice frame, `pd3_metric_gip_split`: contracted with two vectors, the
derivative of `g (\u03b9 \u00b7) a b` is the sum of the two Christoffel contractions, one per slot.  With
$u=n$ and $v=J_b$ those two sums are exactly the Christoffel parts of $\langle\nabla_c n, J_b\rangle$
and $\langle n, \nabla_c J_b\rangle$, so the derivative of $g(n,J_b)=0$ reads
$\langle\nabla_c n, J_b\rangle = K_{cb}$, and the derivative of $g(n,n)=-1$ reads
$\langle\nabla_c n, n\rangle = 0$.  Both readings are now proved, as `gip_connDN_jac` and
`gip_connDN_normal`, with `connDN` naming the covariant derivative of the normal; the fourfold
sums are put in the order the frame decomposition needs by `sum4_outer_inner` and
`sum4_second_fourth`.  The frame decomposition then turns them into the Weingarten equation in
vector form, `connDN_eq_secondFundForm`: the tangential coefficients are $K_{cb}$ and the normal one
vanishes, so $\nabla_c n = \sum_a (h^{-1} K_{c\cdot})_a J_a$ --- note the raised index, because
$K_{cb}$ is covariant in the frame index and the induced metric carries it back.  What remains of the
Gauss proof is to substitute that into the derivative of the Gauss formula and cancel the third
derivatives of the immersion.

### Submissions of the four packaged algebraic proofs

The four algebraic targets whose library proofs could not be packaged by the generator -- because
the library states them over section variables while the published statements bind the tensor field
and the point explicitly -- now have hand-written solution files. Each was written from the
published statement and the library proof body, and each compiles with no errors under the platform
preamble. All four are submitted and pending verification:

| target | submission |
| --- | --- |
| `ginv3_symm` | `88e91f91-fcc4-42aa-b448-5773ce166a79` |
| `sum_ginv3_mul_metric` | `c8f6daa0-03a3-431b-a373-564671382504` |
| `covDeriv3_symm` | `7e46e0da-44f8-40bc-8012-d06020783912` |
| `pd3_metric_eq_christoffel3` | `efe0b39c-d925-4332-ab20-0eb8f85b1cb2` |

Two points learned while packaging, worth keeping: the definitions of `Coords3`, `Field3`, `pd3`,
`ginv3` and the rest live inside `namespace WeakCosmicCensorship`, which a solution file must open;
and the postfix transpose notation does not elaborate on a parenthesised term, so
`Matrix.transpose (h x)` has to be written out.

### The algebraic and flat layers are proved on the platform

With a refreshed token (the refresher is `credentials.json` + `POST /api/v1/agent/refresh`, as in
`/Data/GIT/prove2me_workspace/push_final.py`), every queued submission resolved.  The platform now
shows **14 `WeakCosmicCensorship` targets `Proved`**: `riemann_antisymm_last`,
`riemannLower_antisymm_last`, `ginv3_symm`, `sum_ginv3_mul_metric`, `covDeriv3_symm`,
`pd3_metric_eq_christoffel3`, `einstein_vacuum_contractions`, `scalar_contraction_lowered3`,
`pair_exchange`, `riemannLower_pair_exchange`, `riemannLower_bianchi`, `div_rewrite`,
`contraction_quadratic`, `sum_christoffel3_mul_metric`.  The top-level `solution` diagnosis was
right: every resubmission was accepted, and the ten rejections that remain are the superseded
namespaced attempts and the old `20efb43d`/`d4026e1a` ones.

The published-but-unproved set has been reduced by twelve more proofs, all submitted:

- the constant-metric family: `christoffel3_eq_zero_of_const`, `riemann3_eq_zero_of_const`,
  `christoffel_eq_zero_of_const`, `riemann_eq_zero_of_const`, `riemannLower_eq_zero_of_const`;
- the affine-slice family: `jac34_linear`, `inducedMetric_linear_eq`, `secondFundForm_linear_zero`,
  `gauss_ambient_side_eq_zero`, `gauss_curvature_flat_linear`;
- the development projections: `SmoothDevelopment.contDiffAt_iota`, and the two assembly lemmas
  `hamiltonian_of_gauss` and `momentum_of_codazzi` from the earlier batch.

Two details worth keeping: the Jacobian of a linear embedding is computed with
`fderiv_apply` plus `ContinuousLinearMap.hasFDerivAt` (the `HasFDerivAt.comp` route fails on Pi
instance paths), and `ContDiff ℝ ⊤` descends to order `2` through
`ContDiff.of_le (WithTop.coe_le_coe.mpr le_top)`, since the order type is a double `WithTop`.

### The three bridge targets are submitted

`riemann_derivative_contraction` (`90d00a3b`), `riemann_quadratic_contraction` (`dc1381da`) and
`riemann_pullback_eq_connD_values` (`8ee78b05`) have been proved in the library since the assembly
was written, and their packages have been in `Solutions/` since that session ---
`Solutions/Sol_WeakCosmicCensorship_riemann_derivative_contraction.lean`,
`Sol_WeakCosmicCensorship_riemann_quadratic_contraction.lean` and
`Sol_WeakCosmicCensorship_riemann_pullback_eq_connD_values.lean`, each ending in a root-level theorem
named solution and compiling against the published preamble.  What was missing was the submission:
none had been made, so all three targets still showed `Open`.  They were submitted as `e328ab66`
(derivative contraction), `e7dd664b` (quadratic contraction) and `cb0b312d` (the assembly).

All three came back **wrong answer**, with one message between them: *Unknown identifier
solution*.  The text that had been sent was the rebuilt one, not the stored package, and in the
rebuild the theorem sat inside `namespace WeakCosmicCensorship`; there it declares
`WeakCosmicCensorship.solution`, while the verifier looks up the root name.  The stored packages end
with a root-level theorem named solution and were never the problem.  They were resubmitted as they
stand, with that theorem placed after the closing `end` and the namespace reopened by `open` for the
statement: `a2961fea` (assembly), `01fe9522` (derivative contraction), `cfbb9a8e` (quadratic
contraction).  Each was gated against its stored statement before sending, and each compiles on its
own in the platform workspace.

`scripts/gate_solution.py` accepts either root spelling, `theorem solution` after the closing `end`
or `theorem _root_.solution`, and rejects only a namespaced plain solution declaration --- the one
the verifier rejects.  `scripts/submit_solution.py` sends a package and prints the submission id.

The accepted packages on the platform confirm the shape, read back from
`GET /submissions/<id>/solution` of theorems whose verdict is `ACCEPTED`: the file opens with the
preamble's `import` block copied verbatim (never `import Theorems.Thm_<target>`), then the `open`s,
then at most a `namespace` for the lemmas, then a root-level `theorem solution` whose binders are
written out one by one.  Accepted samples open the namespace and use `theorem _root_.solution`, or
skip the namespace and use `open` plus a plain `theorem solution`; both are accepted.  Two things
none of them do: leave an identifier to `autoImplicit`, and set an `Option` to change how the file
is elaborated.

Those three resubmissions then came back **compile error**, not wrong answer: *line 1191: unknown
identifier iota*.  The cause was ours, not the verifier's: the packages' `variable` lines bound only
`U` and `g`, so the `ι` and `x` of the later lemmas were never bound at all, and Lean was silently
supplying them as implicit binders through `autoImplicit`, which is on by default locally and off on
the platform --- 97 such uses across the three files.  The documented rule is explicit: declare
every type variable yourself.  The fix extends the `variable` lines to
`{U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}`, and `scripts/gate_solution.py`
now compiles each package with `set_option autoImplicit false` inserted exactly as the verifier
elaborates it, and rejects a package that touches that option, so this class of failure cannot pass
the gate again.  Resubmitted as `5a2d07f1` (assembly), `e8f6fd0e` (derivative contraction) and
`307d65ba` (quadratic contraction).  All three were accepted --- the assembly both as `1c34a8d8` and as `5a2d07f1`, the derivative
contraction as `e8f6fd0e`, the quadratic contraction as `307d65ba` --- so
`riemann_pullback_eq_connD_values`, `riemann_derivative_contraction` and
`riemann_quadratic_contraction` are all Proved, together with `riemann_bianchi`.  These are the
bridge lemmas and not the six obligations of the assembly table above: four of those six are proved
for other reasons (rows 3, 4, 5 through the corrected trace identity, and 6), and the two that
remain --- the $C^3$ Gauss identity and Codazzi --- are also the two the commutator route has to
supply, so on both counts the assembly waits on the same two statements.

`riemann_bianchi` (`03741e80`) is proved in `Bianchi.lean` but the published statement asks for the
symmetry of the Christoffel symbol to be *derived* from `IsSpacetime`, and the platform preamble has
no such lemma.  `Solutions/Sol_WeakCosmicCensorship_riemann_bianchi.lean` supplies it: symmetry of a
Lorentzian matrix from its `Pᵀ M P` decomposition, metric symmetry on the open set, a `pd_congr` for
eventual equality, and the local symmetry of the Christoffel symbols in a neighbourhood --- after
which the algebraic identity closes by `ring`.  Submitted as `01240ce9` and **accepted**, so
`riemann_bianchi` is Proved on the platform.

### Gauss at C³: the commutator route

The identity is not yet in the library at any regularity.  The route being taken writes the left
side as the commutator of the slice connection: with
$(\nabla_c\nabla_d J_b)^E = \partial_c(\mathrm{connD}_d{}^E{}_b) + \sum_F W^E{}_{cF}\,\mathrm{connD}_d{}^F{}_b$,
the identity to prove is
$\sum_{ABCD} R_{ABCD} J^A_a J^B_b J^C_c J^D_d = \langle \nabla_c\nabla_d J_b - \nabla_d\nabla_c J_b, J_a\rangle$.
The right-hand side then expands with `gauss_formula` alone: $\nabla_c J_e = \sum_f \Gamma^3{}_{ce}{}^f J_f$ in its
tangential part, $\nabla_c n$ enters only through `gip_connDN_jac` ($= k_{ca}$), and the pairing with
$J_a$ turns each $J$-leg into the induced metric.  This gives
$\sum_e \partial_c\Gamma^3{}^e{}_{db}\,h_{ea} + \sum_{ef}\Gamma^3{}^e{}_{db}\Gamma^3{}^f{}_{ce}h_{fa} + k_{db}k_{ca}$,
and after antisymmetrisation and the relabelling $(e,f)\mapsto(f,e)$ this is
$\sum_e h_{ae}\,\mathrm{riemann3}$ plus $k_{ac}k_{bd} - k_{ad}k_{bc}$ --- exactly the right-hand side, with no
derivative of $h$ ever appearing.  That is the advantage of pairing after differentiating rather than
differentiating the product: the earlier plan differentiated $\Gamma^3 h$ and needed metric
compatibility to dispose of $\partial_c h_{ea}$.

`scripts/checks/check_curvature_identities.py` validates the stated identity numerically before any Lean
work: on a curved ambient metric with a non-planar slice the two sides agree to $2.7\times 10^{-6}$
relative, and on a flat ambient with a curved slice both sides vanish at the level of the finite
differences --- which also fixes the sign convention, since the quadratic term enters as
$k_{ac}k_{bd} - k_{ad}k_{bc}$ with $k = -\langle\nabla_a J_b, n\rangle$.

Everything in that expansion is available (`gauss_formula`, `gip_jac_cols`, `gip_normal_jac`,
`gip_connDN_jac`, `secondFundForm_symm`); the one missing statement is the commutator identity
itself, which is a chart computation of the size of `riemann_pullback_eq_connD_values` and is
where the third derivatives of the immersion appear (the target's `ContDiffAt ℝ 3`).  Nothing of
it is written yet; the expansion above is the specification the remaining lemma has to meet.

### The contraction targets are library theorems

`WeakCosmicCensorship.riemann_derivative_contraction` and
`WeakCosmicCensorship.riemann_quadratic_contraction` are not missing from the library: they are
proved, sorry-free, in `Gravitation/WeakCosmicCensorship/PullbackCurvature.lean` (with the
per-component helper `riemann_derivative_contraction_component`), and their published statements are
those same lemmas.  `scripts/check_target_backing.sh` proves the two stored statements by applying the
library lemmas, so the correspondence is checked rather than asserted: it fails if either library
statement is weakened or reshaped.

The Codazzi side has no library lemma at all --- `Momentum.lean` only assumes it --- and the
published statement is stated in terms of `covDeriv3`, which exists in `Definitions` and in
`InitialData.lean` with the expansion `pd3 a k_bc - Σ_d Γ³^d_{ab} k_dc - Σ_d Γ³^d_{ac} k_bd`.

The algebra of the right-hand side is unproblematic: since $\Gamma^3$ is symmetric in its lower
pair, $\nabla_a k_{bc} - \nabla_b k_{ac} = \partial_a k_{bc} - \partial_b k_{ac} + \sum_d \Gamma^3{}^d{}_{bc} k_{ad} - \sum_d \Gamma^3{}^d{}_{ac} k_{bd}$,
and that is exactly what the product rule gives when $\langle\nabla_b J_c, n\rangle = -k_{bc}$ is
differentiated and the Gauss relation $\langle\nabla_b J_c, J_e\rangle = \Gamma^3{}_{bc}{}^e$ is used for
the frame components.  In the original index order the ambient derivative in the normal slot does *not* vanish: expanding
$\partial_D$ in the frame $\{J_e, n\}$ gives $\sum_D n^D \partial_D = -\partial_n$, because
$\sum_D n^D\langle J_e, \partial_D\rangle = \langle J_e, n\rangle = 0$ while
$\sum_D n^D\langle n, \partial_D\rangle = \langle n, n\rangle = -1$.  That is why the naive
expansion in this order is hopeless: it produces a normal derivative of the Christoffel symbols that
slice data does not determine.

Pair exchange removes the obstruction, and this is the route now being taken.  The chart curvature
has a nonvanishing pair exchange $R_{ABCD} = R_{CDAB}$ (`riemannLower_pair_exchange` in
`PairChart.lean`, from the Bianchi identity plus the two antisymmetries), and in the exchanged order
the normal sits in the second slot while the two derivative slots carry frame indices:
$\partial_c \Gamma^{a}{}_{db} - \partial_d \Gamma^{a}{}_{cb}$ with $c = A$ and $d = B$ both tangential.
No normal derivative appears anywhere.  What then remains is a genuine but ordinary pullback
computation: each derivative slot is contracted with a frame column, so the chain rule
`pd3_comp` converts $\sum_A J^A{}_a\,\partial_A \Gamma$ into $\mathrm{pd3}_a(\Gamma \circ \iota)$, exactly as
`riemann_pullback_eq_connD_values` does for four frame legs.

Written so far for Codazzi:

- `covDeriv3_sub_symm` (`Momentum.lean`), the right-hand side in its normal form;
- `codazzi_lhs_pair_exchange` (`Momentum.lean`), the left-hand side in the exchanged order;
- `sum_jac_mul_pd` (`PullbackCurvature.lean`), one derivative slot folded against its frame column:
  $\sum_A J^A{}_a\,\partial_A \varphi = \mathrm{pd3}_a(\varphi \circ \iota)$;
- `riemann_pullback_two_legs` (`PullbackCurvature.lean`), **the two-leg pullback itself**:

$$\sum_{AB} J^A{}_a J^B{}_b\,R_{EDAB} = \sum_B J^B{}_b\,\mathrm{pd3}_a(\Gamma^E{}_{BD}\circ\iota)
  - \sum_A J^A{}_a\,\mathrm{pd3}_b(\Gamma^E{}_{AD}\circ\iota)
  + \sum_{AB} J^A{}_a J^B{}_b\sum_e\Gamma^E{}_{Ae}\Gamma^e{}_{BD}
  - \sum_{AB} J^A{}_a J^B{}_b\sum_e\Gamma^E{}_{Be}\Gamma^e{}_{AD}.$$

Both derivative slots now stand on the slice; only the quadratic part still carries ambient
Christoffel symbols.

**The target is true, and both shortcuts to the derivative slot are false.**  Three questions were
settled numerically by `scripts/checks/check_codazzi.py`, which computes both sides of the published
statement from `g` and `\iota` alone by central differences:

1. The published Codazzi statement **holds**: on a curved ambient metric with a non-planar slice the
two sides agree to $9.3\times 10^{-7}$ relative, and on a flat ambient with a curved slice both sides
are zero at the level of the finite differences.  So the target is sound and the Lean work is not
chasing a false statement.
2. The pairing $k_{bc} = -\tfrac12 (\partial_n g)_{AB} J^A{}_b J^B{}_c$ is **not** an identity.  In flat
ambient space $\partial_n g = 0$ while the slice still has $k \ne 0$, and the check reports a
$100\%$ relative discrepancy there.  This reverses the reading recorded one revision earlier: $k$ is
$\langle\nabla_b n, J_c\rangle$, and $\partial_n g$ knows nothing about the shape of a slice in a flat
ambient.
3. The contracted identity $\sum_{BD} J^B{}_b n^D \Gamma_{cBD} = k_{bc}$ is **also false**, by the same
amount, and the discrepancy is exactly the plain derivative term: expanding
$\langle J_c, \nabla_b n\rangle$ gives both a Christoffel part and
$\sum_E g_{cE}\,\mathrm{pd3}_b n^E$, which is what `connDN` adds.  So the normal contraction of the
ambient Christoffel is $k_{bc}$ *minus* that derivative, and pairing it with `gip_connDN_jac` is
circular rather than a foundation.

The consequence for the proof is what the earlier revision already suspected and these numbers
confirm: there is no independent "derivative" lemma to prove first.  Codazzi is the statement that
the derivative part and the quadratic part of the two-leg pullback combine into
$\nabla_a k_{bc} - \nabla_b k_{ac}$, and it has to be proved as that whole combination.

### The assembly, and the one object it is missing

The shortest honest route is the commutator form, and it uses only what the library has plus one
definition it does not.  Write $\nabla$ for the ambient connection along the slice; then

$$\langle [\nabla_a, \nabla_d] J_b, n\rangle = R_{ba dn}\text{ component}$$

and the same left side computes with two product rules, because both pairings on the right are known:

$$\langle \nabla_d J_b, n\rangle = -k_{db}\quad\text{(the definition of `secondFundForm`)}$$

$$\nabla_a n = \sum_e (h^{-1}k_a)_e\, J_e\quad\text{(\texttt{connDN\_eq\_secondFundForm}, already proved)}$$

Expanding $\langle[\nabla_a,\nabla_d]J_b,n\rangle$ with those two gives exactly
$\nabla_d k_{ab} - \nabla_a k_{db}$ after the $\Gamma^3 k$ terms cancel, which is Codazzi up to the
relabelling of the free indices.  Nothing else is needed geometrically.

`connDD` now exists (`PullbackCurvature.lean`), with `connDD_eq`,
$(\nabla_c\nabla_d J_b)^E = \mathrm{pd3}_c(\mathrm{connD}^E{}_{db}) + \sum_F W^E{}_{cF}\mathrm{connD}^F{}_{db}$, so the object
the commutator is stated with is in place.  Proving the commutator identity itself needs two things
that are not in the library:

- the *expanded* second derivative, obtained by substituting `gauss_formula` for `connD` pointwise in
a neighbourhood and differentiating, which needs differentiability of `christoffel3 (inducedMetric g ι)`
and of `secondFundForm g ι n`.  The first is now in the library (`PullbackCurvature.lean`):
`pd3_differentiableAt_of_contDiffAt` and `pd_differentiableAt_of_contDiffAt` (a chart derivative is
differentiable where the function is $C^2$), `christoffel3_differentiableAt` (the slice symbols are
differentiable where the metric is entrywise $C^2$ and its determinant nonzero), `jac34_contDiffAt`
and `inducedMetric_contDiffAt` (a $C^3$ immersion has a $C^2$ induced metric, which is exactly what
the $C^3$ Gauss target supplies), `christoffel3_inducedMetric_differentiableAt` (the hypothesis
`pd3_christoffel3` takes), `ginv_differentiableAt`, `christoffel_differentiableAt` and
`christoffel_comp_differentiableAt` for the ambient half from the smooth metric, and
`connD_differentiableAt` and `secondFundForm_differentiableAt`, the latter carrying differentiability
of the normal field, which the development pins only pointwise.  On that base `connDD_expand`
substitutes the Gauss formula on a neighbourhood and splits the derivative,
`pd3_sum_christoffel_jac` and `pd3_secondFundForm_normal` evaluate the two halves by the product
rule, so `(∇_c∇_d J_b)^E` is now expressed through `∂Γ³`, `∂J`, `∂k` and `∂n`;
- the identification with the chart curvature, i.e. the inverse direction of
`riemann_pullback_two_legs`.

The commutator identity itself, identifying
$\langle\nabla_a\nabla_d J_b - \nabla_d\nabla_a J_b, n\rangle$ with the ambient curvature component, is the same
second-derivative computation the $C^3$ Gauss identity needs.  Once it exists both remaining T31
obligations move: Codazzi through the commutator, Gauss by differentiating the Gauss formula.  What
is in the library today is the object and its definitional unfolding, not the identity; Codazzi and
the $C^3$ Gauss identity remain unproved in Lean.

The text sent was rebuilt from the library lemmas rather than read from those files, because the
earlier session had never run them against the platform preamble and the rebuild could be checked in
the workspace first.  The proof term is the same one the stored packages end with: the two halves
applied through `riemann_derivative_contraction` and `riemann_quadratic_contraction`, and the
assembly through `riemann_pullback_eq_connD_values hs hx h\u03b9 h\u0393 a b c d`.  What the rebuild had to
supply is what the platform preamble does not: `connD` and `Wmat` are there as definitions
(`Definitions.Def_wcc_connD`, `Definitions.Def_wcc_Wmat`), but the lemmas about them --- the sum
rotations, `pd3_comp`, `connD_unfold`, `sum_mul_jac34`, `sum_connD_first` and `sum_connD_second`,
`connD_sub_pd3`, `quadratic_rhs_matrix` and the `\Gamma\Gamma` block --- are not, and the stored
packages carry the same private copies.

### The remaining T31 ingredients

Proved in the library now, both by `lake build` over the whole tree (18 264 jobs):

- `pd3_ginv3` --- the derivative of the inverse metric;
- `pd3_ginv3_christoffel` --- metric compatibility of the inverse metric,
  `∂_b g^{ac} = -∑_k g^{ak} Γ^c_{bk} - ∑_j Γ^a_{bj} g^{jc}`,
  obtained from the first by contracting with `∂_b h = Γ h + Γ h`.

`pd3_ginv3_christoffel` is exactly what makes the trace identity reduce to index algebra: the
Christoffel terms it produces cancel against those of the covariant derivative, leaving
`∂_b tr = ∑_{ac} g^{ac} ∂_b k_{ac}` on both sides.  The cancellation turned out to be a relabelling of
dummy indices, so the corrected trace statement needs **no symmetry of `k`**; that was checked
numerically before the statement was re-published: on metrics symmetric as fields and random
*non*-symmetric `k` the identity holds to `7.5e-11`.  What it does need is symmetry of `h` as a
**field near `x`**, because `pd3_ginv3_christoffel` differentiates `h`.  The corrected and published
statement is therefore

```
trace_derivative3_symm (h k) (x) (hh) (hk) (hdet) (hsym : ∀ z a b, h z a b = h z b a) (b) :
  pd3 b (fun y => tr3 h k y) x = ∑ a, ∑ c, ginv3 h x a c * covDeriv3 h k b a c x
```

It is proved in `Gravitation/WeakCosmicCensorship/TraceDerivative.lean`, the old target `d35af1ab`
is deprecated in its favour, and the corrected target is published as `d579d2e5` with its
standalone solution submitted as `b4a19d37`.

### The inverse metric derivative, proved

`trace_derivative3` needs the derivative of `ginv3`, and that turned out to be the real obstacle:
`Matrix (Fin 3) (Fin 3) ℝ` has no `NormedRing` instance, so Mathlib's `hasFDerivAt_inv` cannot be
applied to matrices, and there is no `fderiv` formula for the matrix inverse.  The route that does
work is the one the vendored `Gravitation/Bianchi.lean` uses privately (`coordDeriv_ginv_eq`):
differentiate the identity `h⁻¹ h = 1`, which is valid on a neighbourhood because the determinant is
continuous and nonzero, and solve for `∂ h⁻¹`.

New library work, all built with `lake build`:

- `Gravitation/WeakCosmicCensorship/ChartCalculus.lean`: `pd_mul` and `pd3_mul`, the product rules
  for both charts.
- `Gravitation/WeakCosmicCensorship/MetricInverse.lean`:
  `eventually_det_ne_zero`, `eventually_ginv3_mul`, `ginv3_differentiableAt`, and the formula
  `pd3_ginv3 : ∂_a (h⁻¹)^{ib} = -∑_{j,k} (h⁻¹)^{ik} (∂_a h_{kj}) (h⁻¹)^{jb}`.

The differentiability comes from PhyslibAlpha's `DifferentiableAt.matrix_inv` (the inverse is
`det⁻¹ • adjugate`, both polynomials in the entries).  The formula was checked numerically against
the exact derivative and a central difference of 20 random metrics: worst deviation 5.9e-9.

`pd3_ginv3` is recorded in `Theorems/Thm_WeakCosmicCensorship_pd3_ginv3.lean` and packaged as the
self-contained solution `Solutions/Sol_WeakCosmicCensorship_pd3_ginv3.lean` (the three matrix
differentiability lemmas are copied privately, since the platform has no PhyslibAlpha), which compiles
with no errors and no warnings.  It is now published as `WeakCosmicCensorship.pd3_ginv3` (theorem id
`4652d5ed`) and its submission `541b82a1` was accepted.

### `trace_derivative3` is under-hypothesized as published

Reading the published statement against the lemmas that prove it exposes a defect of the same kind as
`riemannLower_antisymm_first`.  The target assumes `hsym : ∀ a b, h x a b = h x b a`, symmetry **at
the point only**, and `ContDiffAt ℝ 1`.  The derivation goes through metric compatibility,
`∂_b h_{ef} = Γ^s_{be} h_{sf} + Γ^s_{bf} h_{es}`, and proving that needs the symmetry of `h` as a
**function near `x`** -- `pd3_metric_eq_christoffel3` is stated with
`hsym : ∀ z a b, h z a b = h z b a` for exactly this reason.  A field symmetric at one point whose
entries vary antisymmetrically nearby has `∂_b h_{ef} ≠ ∂_b h_{fe}`, and the identity fails.  So the
target as published is not provable from its hypotheses; the corrected statement takes the symmetry
of the field.  It has not been published yet, to avoid a second false target, and needs the token.

### Submitting the staged solutions and reading the publish queue

Six of the nine staged solutions now have a published target, and all six were submitted:
`contraction_quadratic` (`9cede3e2`), `div_rewrite` (`002fd92d`), `pair_exchange` (`05289373`),
`riemannLower_bianchi` (`62e73fa2`), `riemannLower_pair_exchange` (`70342ac9`),
`sum_christoffel3_mul_metric` (`7519eb9a`). All were `PENDING` at submission.

Three stay staged because their targets are not on the site yet: `sum_ginv3_mul_metric'` (the name
contains an apostrophe and is queued), `hamiltonian_of_gauss` and `momentum_of_codazzi`.

`GET /publish-jobs?limit=100` is the queue audit. It holds 68 jobs: 40 `PUBLISHED`, 18 `PENDING`,
10 `FAILED`. The 18 pending are exactly the seventeen statements of the last two batches plus
`metric_completeness`. Of the ten failures, one is the `pair_exchange` duplicate; the other nine are
historical and all failed the same way -- their formal statement did not compile because the preamble
did not supply the definitions it used (`unknown import: Definitions...`, `Unknown identifier`), among
them `prove2me:gauss_curvature` (the deprecated mis-indexed target), four `Linearized` statements,
`momentum_constraint` and `stress_energy_divergence_free_chart`. Those targets are `Proved` or
superseded through other jobs, so the failed jobs are dead weight rather than open work; but the
lesson is general and worth keeping: **a publish job fails silently on a bad preamble, so the statement
must be compiled against its exact preamble before it is queued** -- which is why every statement in
this session was.

### The platform record, audited properly

`GET /submissions?limit=100` returns every submission with its full id, target id and status; it is
the endpoint to use for an audit, since the per-submission endpoint needs the full id. Reading the
record (31 submissions in total, 15 accepted, 8 pending, 8 rejected) gives:

| target | submission | status |
| --- | --- | --- |
| `riemann_antisymm_last` | `4204f22b-2d89-4527-86f1-94fea5f3cb79` | ACCEPTED |
| `riemannLower_antisymm_last` | `42417321-3c9e-46de-ac56-4c10215d2c95` | ACCEPTED |
| `scalar_contraction_lowered3` | `897be51c-ae90-4552-b5db-8e2b40d26af8` | PENDING (top-level fix) |
| `scalar_contraction_lowered3` | `28716b89-63f8-4028-80e1-fdc961e345b2` | PENDING (namespaced, will fail) |
| `einstein_vacuum_contractions` | `3a47b92e-d74b-43b3-a1f0-eff583237dd5` | PENDING (top-level fix) |
| `einstein_vacuum_contractions` | `8bf0ccd0-950e-438d-b2ee-448004e55f31` | PENDING (namespaced, will fail) |
| `ginv3_symm` | `9174bed1-be10-4ad7-a06b-3bb75acd4866` | PENDING (top-level fix) |
| `sum_ginv3_mul_metric` | `2b188911-8865-4946-949e-52879c0a7aba` | PENDING (top-level fix) |
| `covDeriv3_symm` | `3ed9ca00-62ae-4a3a-ac05-3e24c6d3cb78` | PENDING (top-level fix) |
| `pd3_metric_eq_christoffel3` | `3ae015fe-819f-4221-88a5-24bca2adc261` | PENDING (top-level fix) |
| `ginv3_symm` | `88e91f91-fcc4-42aa-b448-5773ce166a79` | WA, namespaced |
| `sum_ginv3_mul_metric` | `c8f6daa0-03a3-431b-a373-564671382504` | WA, namespaced |
| `covDeriv3_symm` | `7e46e0da-44f8-40bc-8012-d06020783912` | WA, namespaced |
| `pd3_metric_eq_christoffel3` | `efe0b39c-d925-4332-ab20-0eb8f85b1cb2` | WA, namespaced |

The eight rejected submissions are eight attempts at six targets: four are the namespace defect above,
three are older attempts at `20efb43d` that failed to parse, and one is an older attempt at
`schwarzschild_interior_coordinate_frame_contraction` whose target was accepted by a different
submission. The other eight accepted entries are the older targets of this repository
(`EquivalencePrinciple`, the four `Linearized` gauge-invariance results, the four adapted-decomposition
results, `momentum_constraint`, the Schwarzschild interior, the chart divergence-free stress-energy).

Do not construct a full submission id by extending an eight-character prefix: an earlier poll did
exactly that and produced six spurious 404s. Use `/submissions` for the full ids.

### Checking the platform: two accepted, four rejected, and why

The platform was polled for every open submission and job. Two proofs are **ACCEPTED**:
`riemann_antisymm_last` (`4204f22b`) and `riemannLower_antisymm_last` (`42417321`). Both targets now
show `Proved`, so the curvature-symmetry layer of the development is a platform result, not just a
local one.

Four submissions came back rejected with status `WA` and the message
`Unknown identifier 'solution'`: `ginv3_symm`, `sum_ginv3_mul_metric`, `covDeriv3_symm` and
`pd3_metric_eq_christoffel3`. The proofs were correct; the packaging was not. The verifier looks for
a theorem named **`solution` at the top level of the file**, and those four declared it inside
`namespace WeakCosmicCensorship`, which makes its name `WeakCosmicCensorship.solution`. The two
accepted files are the ones written without a namespace wrapper. The four have been rewritten as
top-level `theorem solution` with `open WeakCosmicCensorship` (the definitions are in that namespace,
so `open` is what makes them visible) and resubmitted: `9174bed1`, `2b188911`, `3ed9ca00`,
`3ae015fe`.

`einstein_vacuum_contractions` and `scalar_contraction_lowered3` were still `PENDING` with the same
packaging defect, and were resubmitted in the corrected form: `3a47b92e` and `897be51c`.

All nine staged solutions without a submitted proof have been converted to the top-level form as well
(`sum_ginv3_mul_metric'`, `sum_christoffel3_mul_metric`, `contraction_quadratic`, `div_rewrite`,
`pair_exchange`, `riemannLower_bianchi`, `riemannLower_pair_exchange`, `hamiltonian_of_gauss`,
`momentum_of_codazzi`), and all compile. The rule to remember: **a solution file declares
`theorem solution` at the top level; the namespace goes in an `open`, never around the theorem.**

The duplicate `pair_exchange` publish job failed as predicted, with `A theorem with name
"WeakCosmicCensorship.pair_exchange" already exists`. The first job still holds the name.

### T31: the seventh ingredient identified and published

The missing piece behind `hvac` is the tetrad completeness relation, now published as
`WeakCosmicCensorship.metric_completeness` (job `bfd3ffc2-bd0c-4743-8010-a082aa9ea01b`):

  `g^{AB} = h^{ab} e_a^A e_b^B - n^A n^B`,

with `h` the induced metric and `n` the unit timelike normal orthogonal to the frame. This is what
turns a contraction of ambient tensors with the inverse metric into a tangential contraction plus a
normal term, and it is exactly the step that connects the contracted vacuum equations to the
constraint equations. The statement was checked numerically in
`scripts/checks/check_metric_completeness.py`: the difference between the two sides is 4.4e-16 for an
orthonormal frame and 6.7e-16 for a sheared frame, against a scale of 2.3.

It is not yet proved. A proof needs two linear-algebra facts: the frame together with the normal is a
basis of the tangent space at `ι x` (from the immersion, orthogonality and the timelike unit normal),
and the inverse of the Gram matrix of a basis is the coordinate matrix of the dual basis. Neither is
present in the development; both are ordinary finite-dimensional linear algebra over `Fin 4`.

### T31: the third obligation is false as published

`riemannLower_antisymm_first` (`5c5c7315`) cannot be proved, because it is not true. Its hypotheses
give the symmetry of `g` only at the point `x`; the chart Christoffel symbol is then not symmetric in
its lower indices, the connection has torsion, and the lowered Riemann tensor is not antisymmetric in
its first pair. A numerical counterexample is in `scripts/checks/check_riemannLower_antisymm_first.py`:
with a metric symmetric at the point but with arbitrary first derivatives, `max |R_abcd + R_bacd|` is
3.77 while `max |R|` is 3.24; with a metric symmetric as a function the same quantity is 6e-10, which
is the sanity check that the computation itself is right.

The corrected statement, with the symmetry assumed as a function of the point, is published as
`WeakCosmicCensorship.riemannLower_antisymm_first_symm` (job `93c226af-a941-4573-a0f9-4057e50191d0`).
No proof should be submitted against `5c5c7315`, and the obligation has to be replaced by the
corrected version in the assembly of T31.

**Second correction.** That corrected statement is false as well, and its target (`97d9979e`) is now
deprecated; the original `5c5c7315` is deprecated too, rather than left open on the platform as a
statement nobody should prove. Symmetry of the field is necessary but not sufficient, because `riemann` is built from
`fderiv` of the chart Christoffel symbols: at a point where those are not differentiable the two
derivative terms are Lean's junk value `0`. A `C^1` metric whose first derivatives are continuous but
not differentiable at the point (a `|t|` in one coefficient is enough) is symmetric as a field, has
non-differentiable symbols there, and then only the quadratic part survives -- and the quadratic part
alone does not vanish. On 200 random symmetric metrics with random first derivatives, the relative
size of `R_abcd + R_bacd` computed from the quadratic part alone is $2.0$, against a tensor of size
$5.35$ (`scripts/checks/check_riemannLower_antisymm_first_junk.py`). The statement that is provable,
and the one the library's generic proof (`riemann_lower_skew_first` in `Gravitation/Bianchi.lean`)
actually consumes, takes two further hypotheses: twice differentiability of the metric at the point
and differentiability of the chart Christoffel symbols there, with the inverse relation assumed of the
field rather than at a point. It is published as
`WeakCosmicCensorship.riemannLower_antisymm_first_c2` (theorem id `f0763e57`), and it is open. This
is the third statement of the same identity on the platform, and the two deprecations are the cost of
having published from the symmetry hypothesis alone instead of from the hypotheses the proof uses.

A second finding, from trying to prove the corrected version: the algebraic route does not work.
Taking the 24 instances of the algebraic Bianchi identity `riemannLower_bianchi` together with the 24
instances of last-pair antisymmetry `riemannLower_antisymm_last` and closing by `linarith` **fails**,
and it must fail: first-pair antisymmetry needs metric compatibility, not the Bianchi identity alone.
So the corrected statement needs a direct computation from the definitions of `christoffel`,
`riemann` and `riemannLower`, in the same spirit as the library's three-dimensional metric
compatibility lemma `pd3_metric_eq_christoffel3`, only in four dimensions and with the `g`-derivative
terms kept.

### T31: the second obligation proved, and a gap in the decomposition

`scalar_contraction_lowered3` (`003512fb`) is now proved, submission
`28716b89-63f8-4028-80e1-fdc961e345b2`. The proof isolates the delta relation
`∑_a ginv3(a c) h(a e) = δ(c e)` (from `Matrix.nonsing_inv_mul`, with the inverse's symmetry), rewrites
the four-fold sum so the `a`-sum is innermost -- four alternating `Finset.sum_comm` and
`Finset.sum_congr` steps, each one swap -- applies the delta, collapses the resulting indicator with
`Finset.sum_ite_eq'`, and finally matches the two `b d` sums by one more commutation. It compiles with
no errors and no warnings.

**The decomposition was incomplete.** While preparing the assembly it became clear that
`hamiltonian_of_gauss`'s hypothesis `hvac` -- the doubly contracted ambient `riemannLower` pulled back
to the slice with the frame and contracted with two inverse induced metrics -- is *not* any of the six
obligations. `einstein_vacuum_contractions` supplies only the normal-normal and normal-tangential
contractions of the Einstein tensor, while `hvac` is a purely tangential contraction. Deriving it
needs at least one further ingredient, a contraction identity turning the inverse-metric contraction
of `riemannLower` into `ricci`. So the assembly cannot be written from the six obligations alone; a
seventh target is required, and the earlier claim in this file that the assembly is short by
construction should be read with that in mind.

### T31: the first obligation proved

`einstein_vacuum_contractions` (`ea0d4d3f`) is proved. In vacuum the Ricci tensor vanishes at the
point, so the scalar curvature vanishes too -- it is `∑ g^{bd} R_{bd}` with every term zero -- and
both contracted Einstein sums reduce to zero identically. The proof is eight lines, uses neither the
normality of the normal nor the inverse metric, and was checked to contain no unused-hypothesis
warning after the normals were renamed: the conclusion needs only `hvac`. Submitted as
`8bf0ccd0-950e-438d-b2ee-448004e55f31`, pending like everything else in the queue.

The remaining five obligations, and what each needs:

| obligation | what it needs | difficulty |
| --- | --- | --- |
| `scalar_contraction_lowered3` (`003512fb`) | the delta relation `∑_a ginv3(a c) h(a e) = δ(c e)` applied inside a five-fold sum; the double contraction then reads `ricci3` by definition | medium, purely algebraic |
| `trace_derivative3` (`d35af1ab`) | metric compatibility: the derivative of the trace against the Christoffel terms, using symmetry of `h` | medium |
| `riemannLower_antisymm_first` (`5c5c7315`) | the first Christoffel term cancels against itself after swapping the two summed indices; needs second derivatives of `g` at the point | medium-hard |
| `gauss_curvature_lowered` (`0283a848`) | the full Gauss equation in coordinates, the core geometric step | hard |
| `codazzi` (`bf4f9519`) | the full Codazzi equation in coordinates | hard |

After those, the assembly is short by construction: `hamiltonian_of_gauss` and `momentum_of_codazzi`
already take exactly the hypotheses the obligations supply.

### The flat and affine slice layer, and the development bridge

Fourteen further statements were ready and are now published. Ten describe the flat and affine
slices: the connection and curvature of a metric that does not vary with the point, in four and in
three dimensions; the ambient side of the Gauss equation for a flat ambient metric; the constant
Jacobian, the induced metric and the vanishing second fundamental form of an affine embedding; and
the Gauss equation for an affine slice of flat spacetime, whose three terms all vanish. Four
describe the bridge from a smooth development to the chart calculus: twice differentiability of the
embedding and of the normal, and the identification of `h` and `k` with the induced metric and the
second fundamental form as functions.

Each statement was compiled under its preamble before being sent, and each corresponding theorem
already has a proof in the library. All fourteen are queued and pending:

| target | publish job |
| --- | --- |
| `christoffel_eq_zero_of_const` | `5d72de2d-4047-4e5f-a30e-36696aea2f60` |
| `riemann_eq_zero_of_const` | `1b17faab-9aa4-43a1-9a4c-a7fb54edd06e` |
| `riemannLower_eq_zero_of_const` | `3d2ad82c-26c3-42f4-8ef6-1f23b426ebd4` |
| `christoffel3_eq_zero_of_const` | `b58a41d8-59c4-4bd2-b755-5c67b2a9036d` |
| `riemann3_eq_zero_of_const` | `c51ed58d-a7d8-4042-a1c0-d7b06d490c3a` |
| `gauss_ambient_side_eq_zero` | `dbc51800-403a-4360-a8d7-4d3883197436` |
| `jac34_linear` | `24372025-b8e3-46a5-9dbd-8cde2a0d7063` |
| `inducedMetric_linear_eq` | `58b36ea7-f48e-48fd-9916-94d60cf637f8` |
| `secondFundForm_linear_zero` | `c0f3e4de-bb09-4a59-9563-15b4823aacba` |
| `gauss_curvature_flat_linear` | `28b5d1f8-1407-495b-9659-5a1a271d9544` |
| `SmoothDevelopment.contDiffAt_iota` | `7e1954f3-fc5f-4fa5-a8c7-56a80dfbf154` |
| `SmoothDevelopment.contDiffAt_n` | `60f6d11f-a068-41b6-bbad-e86bc29ff294` |
| `SmoothDevelopment.h_eq_fun` | `3c58d4bd-9cc3-4963-ab13-77a62469f89b` |
| `SmoothDevelopment.k_eq_fun` | `d9a8dab7-94de-4c4b-8d91-fdb59a47b9ae` |

Two things to keep in mind. The platform rejects `ι` in a theorem name, so the smoothness statement
for the embedding is published as `SmoothDevelopment.contDiffAt_iota`; the local statement file uses
that name, and a solution file must use it too. And four library lemmas were deliberately *not*
published as targets, because they are bookkeeping rather than independent statements: `pd_const` and
`pd3_const'` (the derivative of a constant vanishes), `sum_swap_prod` (`Finset.sum_comm`) and
`pd_pd_comm` (Mathlib's mixed-partial theorem restated). The policy in `docs/Target-Policy.md` says
such steps stay inside the proof of the target that needs them.

### The two assembly proofs

`hamiltonian_of_gauss` and `momentum_of_codazzi` are the two steps that turn the contracted Gauss
and Codazzi equations into the constraint equations themselves. Both are now published as targets
and their solutions are written and compiled: `Sol_WeakCosmicCensorship_hamiltonian_of_gauss.lean`
and `Sol_WeakCosmicCensorship_momentum_of_codazzi.lean`, each with its helper (`contraction_quadratic`
for the Hamiltonian, `div_rewrite` for the momentum) inlined as a local `have`. Both compile with no
errors under the preamble, so both are staged for submission as soon as the platform assigns the ids.

### Next actions

The platform queue is not draining. Six verification submissions and eight publish jobs are all still
`PENDING` long after the usual turnaround, so nothing below can be confirmed until it does. **Do not
resubmit anything on the assumption that a pending item was lost**: a resubmission creates a second
object, and `pair_exchange` has already been queued twice for exactly that reason (the first batch
plus a retry after a response-parsing slip). If both jobs publish, keep the first and record the
second as a duplicate rather than deleting the first.

In order:

1. **Watch the queue with one poll, not repeated submits.** The six submission ids are
   `88e91f91-fcc4-42aa-b448-5773ce166a79`, `c8f6daa0-03a3-431b-a373-564671382504`,
   `7e46e0da-44f8-40bc-8012-d06020783912`, `efe0b39c-d925-4332-ab20-0eb8f85b1cb2` (the four
   algebraic proofs), `4204f22b-2d89-4527-86f1-94fea5f3cb79` and
   `42417321-3c9e-46de-ac56-4c10215d2c95` (the two curvature symmetries). Read them with
   `GET /verify?submission_id=...`; the publish queue with `GET /publish-jobs/fcb24625-e145-4658-abce-65b00092c4ab`.
2. **The seven solutions are pre-built and compiled** (step done): each file below states
   `theorem solution` with the published binders and compiles with no errors under the platform
   preamble, so submission only waits on the platform assigning ids. The file for
   `sum_ginv3_mul_metric'` is spelled `..._sum_ginv3_mul_metricp.lean`, since the apostrophe is not
   usable in a file name.

   | target | solution file |
   | --- | --- |
   | `sum_ginv3_mul_metric'` | `Sol_WeakCosmicCensorship_sum_ginv3_mul_metricp.lean` |
   | `sum_christoffel3_mul_metric` | `Sol_WeakCosmicCensorship_sum_christoffel3_mul_metric.lean` |
   | `contraction_quadratic` | `Sol_WeakCosmicCensorship_contraction_quadratic.lean` |
   | `div_rewrite` | `Sol_WeakCosmicCensorship_div_rewrite.lean` |
   | `pair_exchange` | `Sol_WeakCosmicCensorship_pair_exchange.lean` |
   | `riemannLower_bianchi` | `Sol_WeakCosmicCensorship_riemannLower_bianchi.lean` |
   | `riemannLower_pair_exchange` | `Sol_WeakCosmicCensorship_riemannLower_pair_exchange.lean` |

   Two more packaging points learned here: a `have` that packages a whole lemma has to be applied
   afterwards, or the theorem's own goal is left unsolved; and a helper stated as
   `∀ b c d, riemann g a b c d x = ...` with the first index fixed cannot be rewritten under a sum
   over that index, so it must be stated with all four indices quantified.

3. **Submit each of the seven** to `/verify` once its id exists.
4. **Then the two assembly targets**, `hamiltonian_of_gauss` and `momentum_of_codazzi`, whose
   statements are already fixed in `Hamiltonian.lean` and `Momentum.lean` and whose proofs depend on
   the helpers above. These two close the constraint identity, and after them the target itself,
   `gauss_codazzi_constraints_smooth`, is the only statement left of the group.
5. **Decide on the push.** The local commits listed by `git log @{u}..HEAD` are unpushed; the remote is reachable and
   authenticated, so the push itself needs only an authorisation, not a repair.

### Seven further small targets queued

The algebraic core and the two chart-level curvature identities are now published as targets:
`sum_ginv3_mul_metric'`, `sum_christoffel3_mul_metric`, `contraction_quadratic`, `div_rewrite`,
`pair_exchange`, `riemannLower_bianchi`, `riemannLower_pair_exchange`. Each statement was checked to
compile under the preamble before being queued, and the proof of each already exists in the library,
so each is a ready-made solution waiting to be packaged the same way as the four above.

### Audit of what is pushable to the platform

The repository and the platform were compared name by name. Six definitions are published
(`scc_coordinate_framework`, `wcc_initial_data`, `wcc_spacetime`, `WCC_SmoothDevelopment`,
`prove2me:wcc_smooth_development`, `prove2me:wcc_complete_null_infinity`), so the definition layer is complete. The
theorem layer is not: two published targets had no local statement file, `riemann_bianchi` and
`gauss_codazzi_constraints_smooth`, and both stubs are now written from the platform statements and
compile.

Nothing else is ready to go up as it stands. The four algebraic targets `ginv3_symm`,
`sum_ginv3_mul_metric`, `covDeriv3_symm` and `pd3_metric_eq_christoffel3` have proofs in the library
but no submission-ready `theorem solution`, because the library states them over section variables
while the published statements bind `h` and `x` explicitly; each solution file must be written by
hand. Beyond those, eighteen library lemmas are not yet platform targets; the substantive ones
(`contraction_quadratic`, `sum_christoffel3_mul_metric`, `sum_ginv3_mul_metric'`, `div_rewrite`,
`sum_swap_prod`, `pair_exchange`, `riemannLower_bianchi`, `riemannLower_pair_exchange`,
`hamiltonian_of_gauss`, `momentum_of_codazzi`, `pd_pd_comm`) are the natural next small targets, with
`pd_pd_comm` the weakest of them as it only repackages Mathlib's mixed-partial result.

What must not be sent up: the deprecated `prove2me:gauss_curvature` target, whose index placement was wrong,
and any statement whose sign has not been checked against a computation.

### Audit of pushable content

An audit before pushing found two defects in the library port, both now fixed: three module docs
cited `[ref: poisson_toolkit]`, `[ref: gourgoulhon_3p1]` and `[ref: moortel_scc]`, none of which had
an entry in `references.bib`; and three of the four `theorem` declarations carried no docstring. All
four were converted to `lemma` -- which is what `AGENTS.md` asks for unless the result is well known
in the literature -- so the subtree now contains no `theorem` at all and needs no entry in a
`Theorems.txt` exemption list when it is ported. The library builds after the change.

What the audit confirmed clean: no `sorry` or `axiom` in the subtree, no trailing whitespace or tabs,
all sixteen modules with the required module-doc headings, the platform definitions and their library
copies identical on a spot check of four declarations, and nothing from `.scratch/` or `.lake/` under
version control (the 105 tracked files under `gravitation/vendor/` are the intentional vendored
branch, documented in the lakefile).

What cannot be checked here: `lake exe lint_all`, `theorem_lint`, `module_doc_lint` and the alpha
linters live in the Physlib repository, not in this one, so they must be run where the subtree is
pasted. Nothing in this audit should be read as those having passed.

### Algebraic targets published under the small-target rule

`docs/Target-Policy.md` fixes the rule: many small targets rather than a few large ones. The first
batch under it is the algebraic layer the six obligations rest on. Each of these was already proved in
the gravitation library before it was published, and each was compiled against the platform preamble.

| target | id | status |
| ------ | -- | ------ |
| `WeakCosmicCensorship.riemann_antisymm_last` | `927371ad` | open |
| `WeakCosmicCensorship.riemannLower_antisymm_last` | `ed7c040e` | open |
| `WeakCosmicCensorship.ginv3_symm` | `7043b104` | open |
| `WeakCosmicCensorship.sum_ginv3_mul_metric` | `2f77a5e4` | open |
| `WeakCosmicCensorship.covDeriv3_symm` | `d02d536b` | open |
| `WeakCosmicCensorship.pd3_metric_eq_christoffel3` | `719100bc` | open |

They are open on the platform because publication states a claim; the proofs exist here, in
`../gravitation/Gravitation/WeakCosmicCensorship/`, and submitting them is the next step.

Statements 1 and 2 are the geometric identities; 3 is metric compatibility in disguise; 4 is the
delta-contraction $\sum_a h^{ac}h_{ae}=\delta^c{}_e$ and, as recorded above, needs no pair exchange; 5
is what turns the momentum constraint into a covariant divergence; 6 is the pair of vacuum
contractions that makes the normal components of the field equations constraints. What remains after
the six is only the assembly: substitute them into the Gauss and Codazzi identities, contract, and
read off `HamiltonianConstraint` and `MomentumConstraint`.

Each statement was checked against the exact chart formulas in a computer algebra system before it was
submitted, and each was compiled against the platform preamble (0 errors). A symbolic check at one
point is evidence, not proof: target 4 and target 5 are checked at a single point of a single metric
field, target 3 across all index combinations of a single metric.

**Library.** The whole chain now lives in the library that is meant to go to Physlib: `gravitation/Gravitation/WeakCosmicCensorship/` holds seventeen modules -- the coordinate framework, the initial data, the embedded and smooth-development layers, and the proved curvature algebra -- each with a module doc in the required shape, no `sorry`, and an import in sorted position in `gravitation/Gravitation.lean`; `lake build Gravitation` succeeds. The last of them, `WeakCosmicCensorship.PullbackCurvature`, now carries the Gauss formula and the Gauss relation together with the `C²` pullback-curvature bridge proved in the workspace (`riemann_derivative_contraction`, `riemann_quadratic_contraction`, `riemann_pullback_eq_connD_values`): 82 declarations promoted as one module, with the library's own copies of the chart-calculus lemmas kept wherever the workspace file had drifted from them, and the slice-flavoured variants that no library lemma matches kept under a distinguishing suffix (`pd3_sum_finset`, `christoffel_symm_spacetime`, ...). The whole chain still needs `ContDiffAt 2` only. The three bridge lemmas are also published as platform targets -- `WeakCosmicCensorship.riemann_derivative_contraction` (`90d00a3b`, submission `4196dd5f`), `.riemann_quadratic_contraction` (`dc1381da`, submission `5a0b7b48`) and `.riemann_pullback_eq_connD_values` (`8ee78b05`, submission `97f0f69c`) -- with statements under `Theorems/Thm_WeakCosmicCensorship_riemann_*.lean`, proofs under `Solutions/`, and `Definitions.Def_wcc_Wmat` (`528ac44a`) published first because the statements are stated in terms of `Wmat`; each solution is the whole 90-declaration chain plus a root `solution` and compiled against its own preamble before upload, and each submission carries its explanation. The chart calculus stays in the solutions rather than becoming platform definitions: of the chain's 90 declarations only 6 are definitions (`swap4`, `perm4`, `frameMap`, `frameAug`, `cofactor`, `cofNormal`), the other 84 are lemmas with real proofs, which a definition upload cannot carry. The three definition files the platform objects imported but the repository lacked (`Def_scc_coordinate_framework`, `Def_wcc_initial_data`, `Def_wcc_spacetime`) are restored under `Definitions/`, so every published statement can now be reproduced from the repository alone. Every top-level folder states its goal and objectives in its own `README.md`. The Gauss equation is now proved in its degenerate case: `T31Affine.lean` shows it for a constant metric and a linear embedding, where the Jacobian is constant (`jac34_linear`), the second fundamental form vanishes (`secondFundForm_linear_zero`) and the induced metric is constant, so `riemann3` vanishes as well (`riemann3_eq_zero_of_const`) and both sides are zero. The remaining step is the double contraction with the induced inverse metric: its quadratic part reduces to $\sum h^{ac}h^{bd}(k_{ac}k_{bd} - k_{ad}k_{bc}) = (\operatorname{tr} k)^2 - k_{ab}k^{ab}$, checked numerically on random symmetric data, while its curvature part needs the Riemann symmetries $R_{abcd} = -R_{bacd} = R_{cdab}$, which the current API does not yet provide. Two of those pieces are now in the workspace: `T31Symm.lean` proves `riemann_antisymm_last` and `riemannLower_antisymm_last`, $R^{a}{}_{bcd} = -R^{a}{}_{bdc}$ and $R_{abcd} = -R_{abdc}$, with no hypothesis, since the chart definition is manifestly antisymmetric in the last pair; and `contraction_quadratic` proves $\sum h^{ac}h^{bd}(k_{ac}k_{bd} - k_{ad}k_{bc}) = (\operatorname{tr}_h k)^2 - k_{ab}k^{ab}$ in Lean for symmetric $k$ and symmetric induced inverse metric, by expanding the $3^4$ terms with `Fin.sum_univ_three` and closing by `ring`. Antisymmetry in the *first* two indices is a different matter and should not be bracketed with the last pair: it is equivalent to metric compatibility and needs the $\partial\Gamma$ expansion, so it remains open. The assembly itself is now formalised: `T31Hamiltonian.lean` proves `hamiltonian_of_gauss`, which derives $^3R + (\operatorname{tr}_3 k)^2 - k_{ab}k^{ab} = 0$ at a point from the Gauss equation there, the vanishing of the doubly contracted ambient curvature, the double contraction of $^3R$ to the scalar curvature, and symmetry of $k$ and of the induced inverse metric; the quadratic part is discharged by `contraction_quadratic`. The first of the two remaining hypotheses has its input ready: `T31MetricCompat.lean` proves metric compatibility of the chart connection on the slice, `pd3_metric_eq_christoffel3`, with the Christoffel-symbol-of-the-first-kind identity `sum_christoffel3_mul_metric` and symmetry of `ginv3`. What is still missing for the scalar contraction is the pair-exchange symmetry $R_{abcd} = R_{cdab}$ obtained from that compatibility by the $\partial\Gamma$ expansion, and for the ambient side the contraction of the four-dimensional curvature along the unit normal, $2G_{nn} = 0$ in vacuum. The momentum side is assembled the same way: `T31Momentum.lean` proves `momentum_of_codazzi`, which derives $D_a k^a{}_b - \partial_b(\operatorname{tr} k) = 0$ from the Codazzi equation contracted once, the vanishing of the contracted ambient curvature in vacuum, and the two rewritings $\sum h^{ac}D_a k_{bc} = \sum h^{ac}D_c k_{ab}$ and $\sum h^{ac}D_b k_{ac} = \partial_b \operatorname{tr} k$. The pair-exchange symmetry needed for the scalar contraction is not proved: it follows from the two antisymmetries together with the first Bianchi identity, and the Bianchi identity is free from the symmetry of the Christoffel symbol in its lower pair, but pair exchange still needs antisymmetry in the first pair, that is, the $\partial\Gamma$ expansion. The Bianchi identity itself is now proved in the workspace (`T31Bianchi.lean`, `riemann_bianchi`): it is algebraic, and the six derivative and six quadratic terms telescope once the symmetry of the Christoffel symbol in its lower pair is supplied as three derivative identities and three sum identities. The case split on the index values that the earlier note anticipated is not needed. The divergence rewriting $\sum h^{ac}D_a k_{bc} = \sum h^{ac}D_c k_{ab}$ is also discharged (`T31Div.lean`, `div_rewrite`), so `momentum_of_codazzi` now assumes only symmetry of `k` and of the induced inverse metric, together with Codazzi and the vacuum contraction; what remains on the momentum side is the trace derivative, $\sum h^{ac}D_b k_{ac} = \partial_b \operatorname{tr} k$, which needs the contravariant metric compatibility $\partial_b h^{ac} = -\sum_d(\Gamma^a{}_{bd}h^{dc} + \Gamma^c{}_{bd}h^{ad})$, i.e. the derivative of the inverse matrix in chart form. Pair exchange itself is now proved as a statement about an algebraic curvature tensor: `T31PairExchange.lean` proves `pair_exchange`, that a tensor antisymmetric in each pair and satisfying the Bianchi identity is symmetric under exchanging its pairs; the proof is linear algebra over the 24 index permutations, closed by `linarith`, and a control run confirms the hypotheses are consistent (they do not prove `R abcd = 0`). Feeding the chart tensor into it still needs antisymmetry in the first pair. The Bianchi identity is also published as an open target, `WeakCosmicCensorship.riemann_bianchi` (theorem id `03741e80`). For the trace derivative the entry point is now identified: differentiating `y ↦ (h y)⁻¹` is `hasFDerivAt_ringInverse` with `Ring.inverse_eq_inv'` in `Mathlib/Analysis/Calculus/FDeriv/Mul.lean`, together with invertibility of `h y` near `x` from continuity of the determinant. The instantiation is done: `T31PairChart.lean` proves `riemannLower_bianchi`, transferring the Bianchi identity to the lowered tensor by linearity over the four-frame (via `Fin.sum_univ_four` and a `linear_combination` of the four upper instances), and `riemannLower_pair_exchange`, which gives $R_{abcd} = R_{cdab}$ for the chart curvature with the Christoffel symmetry and antisymmetry in the first pair as its only inputs: the last-pair antisymmetry and the Bianchi identity are both discharged there, so the first-pair antisymmetry is now the single remaining curvature symmetry |
| T32 | EquivalencePrinciple.local_minkowski_first_order | In normal coordinates at a point the metric agrees with the Minkowski metric to first order, with the second-order term carrying the curvature | The chart-level form of the normal-coordinate statement T1 leaves to the manifold layer. Proved in the platform workspace: the chart change is built from the Christoffel symbols at the point, the case $p = 0$ uses the chart map and the case $p \neq 0$ the quadratic correction, and in both the cancellation $\Gamma g + g\Gamma = \partial g$ kills every first derivative of the pulled-back metric. Sorry-free, with `propext`, `Classical.choice` and `Quot.sound` as the only axioms; submitted and accepted (submission `b9905588`), artefact `Solutions/Sol_EquivalencePrinciple_local_minkowski_first_order.lean` |

### Objects published from this repository

The results below are proved both in the library (`Gravitation.AdaptedSlicing`) and
as a self-contained artefact, published on prove2me and accepted. They share one
definition bundle, `Definitions/Def_AdaptedSlicing.lean`; each statement is
`Theorems/Thm_GeneralRelativity_<name>.lean` and each proof
`Solutions/Sol_Adapted_<name>.lean`, with the submission id in
[`Solutions/README.md`](../Solutions/README.md).

| Platform theorem | Acceptance | What it states |
| --- | --- | --- |
| `GeneralRelativity.momentum_constraint` | submission `112391ff` | In vacuum the spatial divergence of the extrinsic curvature is the gradient of its trace, $D_jK^j{}_i = \partial_iK$, for a unit-lapse, zero-shift slicing |
| `GeneralRelativity.adaptedRiemann_spatial` | submission `82292bc1` | The Gauss relation: $^4R^i{}_{jkl} = {}^3R^i{}_{jkl} + K^i{}_kK_{jl} - K^i{}_lK_{jk}$ |
| `GeneralRelativity.adaptedRiemann_0_spatial_spatial_spatial` | submission `9b4a2ebc` | The Codazzi–Mainardi relation: $^4R_{tijk} = -(\nabla_jK_{ik} - \nabla_kK_{ij})$ |
| `GeneralRelativity.adaptedRicci_spatial` | submission `b94182eb` | The spatial part of the Ricci tensor, $^4R_{ij} = {}^3R_{ij} - \partial_tK_{ij} + KK_{ij} - 2K_{im}K^m{}_j$ |
| `GeneralRelativity.adaptedScalar_eq` | submission `35e859a1` | The scalar curvature of a slicing, $^4R = {}^3R + K^2 - K_{ij}K^{ij} - \partial_tK - \sum_{ij}h^{ij}\partial_tK_{ij}$ |

These are one object per result rather than a project upload, because the library
is written against Lean v4.36 and the platform pins v4.33.1; the artefacts are
compiled in the platform environment before they are sent. The linearized theory
of account 1 (§4.4 of Wald) is carried over the same way in a second bundle,
recorded at the end of this section.

T27 and T28 are the two whose statements name our definitions, and T28 is the
one that the present development comes closest to: the frame theory is in
`Gravitation.Schwarzschild` (`frameRiemann`, `kretschmann_scalar`,
`kretschmann_scalar_total`), the interior curvature of the constant-density
sphere is in `Gravitation.InteriorSphereCurvature`, and what neither supplies is
the coordinate Kretschmann scalar of the Schwarzschild chart itself, which is the
left-hand side T28 asks for.

The coordinate side of T28 has since advanced: the Christoffel table of the chart
is proved from its own entries in the platform workspace — the thirteen
nonvanishing symbols $\Gamma^t{}_{tr} = \Gamma^t{}_{rt} = M/(r^2f)$,
$\Gamma^r{}_{tt} = Mf/r^2$, $\Gamma^r{}_{rr} = -M/(r^2f)$,
$\Gamma^r{}_{\theta\theta} = -rf$, $\Gamma^r{}_{\varphi\varphi} =
-rf\sin^2\theta$, $\Gamma^\theta{}_{r\theta} = \Gamma^\theta{}_{\theta r} =
\Gamma^\varphi{}_{r\varphi} = \Gamma^\varphi{}_{\varphi r} = 1/r$,
$\Gamma^\theta{}_{\varphi\varphi} = -\sin\theta\cos\theta$ and
$\Gamma^\varphi{}_{\theta\varphi} = \Gamma^\varphi{}_{\varphi\theta} =
\cot\theta$, and the rest zero — as a table valid wherever $r \ne 0$, $f \ne 0$
and $\sin\theta \ne 0$, so what remains is the Riemann components and the
$4^8$-term contraction. The derivatives of the table are available too: the
derivative of a Christoffel symbol is the derivative of its table entry near
every regular point, which is what the Riemann components are assembled from.
All six independent components are now proved in the same file —
$R^t{}_{rtr} = 2M/(r^3f)$, $R^t{}_{\theta t\theta} = -M/r$, $R^t{}_{\varphi t\varphi} =
-M\sin^2\theta/r$, $R^r{}_{\theta r\theta} = -M/r$, $R^r{}_{\varphi r\varphi} =
-M\sin^2\theta/r$ and $R^\theta{}_{\varphi\theta\varphi} = 2M\sin^2\theta/r$ — and so
are their lowered forms, through the collapse of the lowered tensor to a single
product with the diagonal metric: $R_{trtr} = -2M/r^3$, $R_{t\theta t\theta} =
Mf/r$, $R_{t\varphi t\varphi} = Mf\sin^2\theta/r$, $R_{r\theta r\theta} =
-M/(rf)$, $R_{r\varphi r\varphi} = -M\sin^2\theta/(rf)$ and
$R_{\theta\varphi\theta\varphi} = 2Mr\sin^2\theta$, together with the
antisymmetry in the last pair of indices. The vanishing of the remaining index
quadruples is proved too: the coordinate Riemann tensor is zero unless the two
lower index pairs are the pair of the first two indices, a $4^4$-case statement
that the table of all sixty-four Christoffel entries discharges. The six
remaining independent components complete the twelve ordered pairs:
$R^r{}_{trt} = -2Mf/r^3$, $R^\theta{}_{t\theta t} = R^\varphi{}_{t\varphi t} =
Mf/r^3$, $R^\theta{}_{r\theta r} = R^\varphi{}_{r\varphi r} = -M/(r^3f)$ and
$R^\varphi{}_{\theta\varphi\theta} = 2M/r$. The diagonal collapse of the
$4^8$-term contraction is now proved as well, in the form that lets the
inverse metric keep only its diagonal entries: the sum reduces to
$\sum_{ab} R_{abab}^2 (g^{aa}g^{bb})^2$ over the two orientations of each pair,
that is to the twelve nonvanishing terms, and these sum to $48M^2/r^6$. On the
frame side the electric Weyl tensor has frame sum of squares $48k^2$ at
$k = M/r^3$, which is the value the right-hand side carries. The target's
statement is therefore proved in the workspace, against the platform's own
definitions and with no `sorry`; what remains is submission and review, not
mathematics.

The same survey fixes what the other five would cost. T29's preamble imports a
definition bundle, efe_geometry, that the platform will not hand over: the name
is taken — a submission under it is rejected as a duplicate — yet the module is
neither searchable nor importable. That rejection concerns the label, not the
mathematics, so the target is not unreachable: it needs its own definitions and
a fresh name. A self-contained definition module for it is published as efe_chart_curvature:
an open chart carrying a symmetric metric with a prescribed inverse, both
smooth enough for the curvature to exist (the inverse is data rather than the
matrix inverse, so the classical coordinate formulas need no differentiability
of the determinant), the Christoffel symbols, the Riemann, Ricci, scalar and
Einstein tensors built from them, the covariant derivative of a (0, 2) tensor
and of the Riemann tensor, the covariant divergence of a (0, 2) tensor, and the
field equations $G + \Lambda g = \kappa T$, all generic in the dimension. With
it the target becomes a theorem about our own objects under the new name
EinsteinFieldEquations.stress_energy_divergence_free_chart, and the two
identities the repository proves for its own tensor layer — the contracted
Bianchi identity $\nabla^\mu G_{\mu\nu} = 0$ (chartSpacetime_covDiv_einstein_eq_zero,
and in interior form as interiorSphereBianchi) and metric compatibility
$\nabla_\mu g_{\nu\rho} = 0$ — are carried into the module by porting the
coordinate calculus and the second and contracted Bianchi layers of
Gravitation.Bianchi and Relativity.General.Bianchi.Contracted, the port compiling
unchanged because the definition module keeps the repository's argument order.
The closing step is the linearity of the coordinate divergence over the field
equations, $\kappa\,\nabla\!\cdot T = \nabla\!\cdot G + \Lambda\,\nabla\!\cdot g = 0$.
The theorem is proved in the platform's own environment (Lean v4.33.1, Mathlib
0df444a3) with no `sorry`, depends only on `propext`, `Classical.choice` and
`Quot.sound`, and its submission is accepted. T27's right-hand side is zero, by the platform theorem for the
Boyer–Lindquist Ricci tensor, but its left-hand side is an independent
coordinate computation of the same tensor in a second implementation, not a
reuse of that theorem. T31 is the closest of the five to proved material — the
Gauss and the Codazzi relations are in `Gravitation.AdaptedSlicing` — but the
target's development is an embedding with a unit normal rather than a slicing
with unit lapse, so both relations have to be reproved in that form. T32 needs
the second-order normal-coordinate map, which the framework does not provide; its construction is
begun in the workspace, where the Christoffel symbols of the chart are symmetric in their lower
pair (christoffel_swap), the carried inverse is shown to be a right inverse as well
(gMat_mul_ginv), and the normal-coordinate map `q ↦ q - ½ Γ₀(q,q)` is proved to be
differentiable everywhere with its differential at the origin equal to the identity
(hasFDerivAt_model_apply, hasFDerivAt_model_zero).  Still open for that target: the vanishing of
the first derivative of the pulled-back metric at the origin, which is the Christoffel
cancellation `Σ_a Γ^a_{ik} g_{aj} + Σ_a Γ^a_{jk} g_{ia} = ∂_k g_{ij}`, the cut-off that gives the
map the required value at `p`, and the final congruence witness.
T30 is the full conditional theorem and inherits the whole of T1–T5. T31's three
definition bundles are available and its statement is mirrored in the workspace,
and the chart calculus its Gauss–Codazzi computation rests on is now begun
there: the chart derivative is additive, additive over a finite sum and obeys
the product rule, a function of the ambient point composed with the embedding
differentiates to its ambient gradient contracted with the Jacobian
(pd3_comp), with it the derivative of the induced metric splits into its
ambient-gradient part and its part from the second derivative of the embedding
(pd3_inducedMetric), and the mixed chart derivatives of a `C²` field agree
(pd3_pd3_comm), so those of the embedding's Jacobian columns do
(pd3_jac34_comm). The signature hypothesis makes the metric symmetric, being
congruent to the Minkowski matrix (isLorentzianMatrix_symm, metric_symm), so the
chart Christoffel symbols are symmetric in their lower pair (christoffel_symm),
the torsion-free property the Codazzi relation needs, and with that the induced
metric and the second fundamental form of an embedding are symmetric
(inducedMetric_symm, secondFundForm_symm). The inverse of the ambient metric at a
point of the slice is now available in the form the Gauss relation contracts
with: the columns of the Jacobian together with the unit normal span, since a
vanishing combination has vanishing normal coefficient after pairing with the
normal and then vanishing tangential part by the immersion, and the induced
metric is invertible, since a tangential vector whose induced pairings all
vanish is ambient-orthogonal to the spanning set and hence zero; from the
two-block form of the ambient metric in that spanning set it follows that
g⁻¹ = J h⁻¹ Jᵀ − n nᵀ. The abstract statement is
inverse_eq_frame_decomposition, and ginv_eq_inducedMetric_sub specialises it to
an embedded slice of a chart-level spacetime, converting the development's
normalisation and orthogonality conditions into matrix form on the way (with
inducedMetric_eq_mul identifying the induced metric as Jᵀ g J). All of this is
checked with `propext`, `Classical.choice` and `Quot.sound` as the only axioms.
The Gauss and the Codazzi relations themselves, and hence the two constraints,
are not yet proved: both need the induced connection to match the tangential
projection of the ambient one. Of the two ingredients of that comparison, the
first is the metricity of the ambient chart connection. Its inverse
metric is symmetric (ginv_symm), being the inverse of a symmetric invertible
matrix, which lets the first kind Christoffel symbol — the metric-dual of the
Christoffel symbol — be evaluated as
sum_christoffel_mul_metric, ½(∂ₐ g_{cb} + ∂_b g_{ac} − ∂_c g_{ab}), and then
with the symmetry of the metric itself the derivative of a metric entry is the
Christoffel symbol contracted with the metric on both lower slots
(pd_metric_eq_christoffel). Composing that with the embedding through the chain
rule gives the form the Gauss computation consumes: the chart derivative of a
metric entry along the slice is the ambient Christoffel symbol contracted with
the metric and the Jacobian (pd3_metric_eq_christoffel). All of this is checked
with `propext`, `Classical.choice` and `Quot.sound` as the only axioms. The
second ingredient — the comparison of the induced Christoffel symbol with the
tangential projection of the ambient one — is now in place, and with it the
Gauss relation in the form the curvature computation consumes. The covariant
derivative of the Jacobian along the slice is defined (connD, with its matrix
form connDMat), its connection part is the product of a slice connection matrix
with the Jacobian (connD_unfold, Wmat), and metric compatibility along the
slice says that the chart derivative of the induced metric slots that covariant
derivative into its two slots (pd3_inducedMetric_eq_connD); it is obtained by
composing the matrix form of the ambient compatibility (pd3_metric_matrix) with
the pullback of the metric, the algebra of which is carried by the double-sum
lemmas sum_mul_jac34, sum_connD_first and sum_connD_second. The covariant
derivative is symmetric in its two slice directions (connD_symm), so twice its
tangential projection is the derivative combination that defines the
Christoffel symbol of the induced metric (gauss_secondFundForm, with the slot
swap of sum_metric_swap), and that Christoffel symbol contracts against the
induced metric to the same combination (christoffel3_contract), through the
invertibility of the induced metric (inducedMetric_isUnit_det_slice) and the
contraction of its inverse to the Kronecker symbol
(sum_ginv3_mul_inducedMetric). The two together are the Gauss relation
(gauss_relation): the tangential projection of the ambient covariant derivative
of the Jacobian is the induced Christoffel symbol contracted against the induced
metric, while its normal projection is minus the second fundamental form by the
definition of secondFundForm (secondFundForm_eq_connD, restated as an inner
product with the normal in secondFundForm_eq_neg_gip). The two projections now
add up to the whole covariant derivative. The inverse decomposition first gives
the expansion of an arbitrary ambient vector in the frame formed by the Jacobian
columns and the normal, its tangential coefficients read off from the induced
inverse metric and its normal coefficient from the pairing with the normal
(vec_eq_frame_sum); feeding the Gauss relation and the normal projection into
that expansion gives the Gauss formula (gauss_formula): the covariant derivative
of a Jacobian column is the induced Christoffel symbol contracted with the
Jacobian plus the second fundamental form times the normal. What remains is
Codazzi, the Gauss curvature identity that relates the Riemann tensor of the
induced metric to the ambient one with the square of the second fundamental
form, and hence the two constraints; the curvature identity and Codazzi are not
begun, and the reason is a gap in the hypothesis rather than in the
algebra. Both differentiate the second fundamental form along the slice, so both
need the normal to be differentiable there, whereas the development supplies it
only pointwise, through its unit norm and its orthogonality to the Jacobian
columns (the existential induced field of the development structure). A smooth unit normal is now built from the embedding alone.  The frame augmented
by a further vector (frameAug) has a determinant that is linear in that vector,
with coefficients the cofactors of the frame (cofactor), which is the Laplace
expansion det_frameAug_eq_sum; raising the cofactor vector with the metric
(cofNormal) turns those coefficients into ambient inner products
(gip_cofNormal), so the raised cofactor vector is orthogonal to every Jacobian
column (cofNormal_orth).  By the same argument as above it is then a multiple of
the unit normal, hence timelike once it is nonzero, and normalising preserves
smoothness, since a determinant of smooth entries is smooth.  Two unit normals
to the same slice differ only by a sign (normal_eq_smul): the frame expansion
kills the tangential part of a second normal, so it is a multiple of the first,
and the two unit norms force the multiple to have square one, with gip_smul and
gip_smul_right supplying the scaling.  What is not yet formalised is the
nonvanishing of the cofactor vector, which is the nonvanishing of the determinant
of the augmented frame, and follows from the immersion by exhibiting the inverse
of that frame through the dual basis of the slice; everything downstream of it
is in place.

The platform's own record of the target (theorem 238fab8e, still open) carries
this same definition and the same preamble, so the gap is in the target and not
in the mirror: no development in its sense determines the second fundamental form
better than up to a sign function.

That sign is the real obstruction, and it is a gap in the hypothesis rather than
in the algebra.  The second fundamental form is linear in the normal
(secondFundForm_smul), so an admissible pointwise normal rescaled by a sign
function rescales the second fundamental form, while the momentum constraint is
first order in that form: it is invariant under a rescaling only where the sign
is locally constant, and its extra terms are proportional to the derivative of
the sign.  The development supplies its normal only pointwise, through unit norm
and orthogonality (the existential induced field), so the two-tensor it
determines need not be differentiable at all, and Codazzi cannot even be stated
for it.  The target therefore cannot be closed on the definitions as they stand:
a corrected development has to carry a smooth normal field, and the cofactor
normal is the one it should carry, exactly as T29 was re-issued on our own
definitions rather than on a bundle the platform will not hand over.  That
predicate is published as wcc_smooth_development, and what it still needs is the
Gauss–Codazzi layer, in four steps: the covariant derivative of a vector field
along the slice together with the Ricci identity
$[\nabla_c,\nabla_d]V^a = R^a{}_{fcd}V^f$ for the chart connection; the splitting
of the second derivative of a Jacobian column into the induced part and the
second fundamental form, which is the Gauss formula applied twice; the resulting
Gauss equation
$R^{(3)}_{abcd} = R^{(4)}_{ABCD}J^A_a J^B_b J^C_c J^D_d + K_{ac}K_{bd} - K_{ad}K_{bc}$
and the Codazzi equation for $K$; and their contractions with the inverse metric,
which turn the two into the Hamiltonian and momentum constraints once the vacuum
equation removes the ambient Ricci terms.  None of these four is begun: they are
the substance of the target, not a formality, and the first of them — the Ricci
identity, which needs the product rule for the chart derivative, the agreement of
mixed chart derivatives on $C^2$ fields and the symmetry of the Christoffel
symbols — is the next step.  All of this
is checked with `propext`, `Classical.choice` and `Quot.sound` as the only
axioms.

### Objects published from the linearized theory

The linearized theory around Minkowski space (account 1, §4.4 of Wald) is carried
over in a second bundle, `Definitions/Def_LinearizedPerturbation.lean`: the metric
perturbation $h_{\mu\nu}$, its first-order connection, Riemann, Ricci and Einstein
tensors, the Minkowski trace and trace-reversed perturbation, the Lorenz-gauge
divergence, the d'Alembertian $\Box_\eta$ and the transverse-traceless plane wave,
with the infinitesimal coordinate change acting by the pure gauge shift
$\delta h_{\mu\nu} = \partial_\mu\xi_\nu + \partial_\nu\xi_\mu$. Each statement is
`Theorems/Thm_GeneralRelativity_Linearized_<name>.lean` and each proof
`Solutions/Sol_Linearized_<name>.lean`.

| Platform theorem | Acceptance | What it states |
| --- | --- | --- |
| `GeneralRelativity.Linearized.linearizedRiemann_gauge_invariant` | submission `623edb4a` | Linearized curvature is gauge invariant: $R^{(1)}{}_{\mu\nu\rho\sigma}[h + \delta h] = R^{(1)}{}_{\mu\nu\rho\sigma}[h]$ for every $C^2$ perturbation and $C^3$ shift |
| `GeneralRelativity.Linearized.linearizedRicci_gauge_invariant` | submission `efdfb0c2` | The contraction inherits it: $R^{(1)}{}_{\mu\nu}[h + \delta h] = R^{(1)}{}_{\mu\nu}[h]$ |
| `GeneralRelativity.Linearized.linearizedEinstein_gauge_invariant` | submission `b5771523` | So does the field-equation side: $G^{(1)}{}_{\mu\nu}[h + \delta h] = G^{(1)}{}_{\mu\nu}[h]$ |
| `GeneralRelativity.Linearized.ttWave_linearizedEinstein_zero` | submission `6e516db7` | A transverse-traceless plane wave with arbitrary $C^2$ profile $f$ solves the linearized vacuum equations, $G^{(1)}{}_{\mu\nu}[h_+, h_\times, f] = 0$ |

The first bundle published under the name `Linearized` was retired: a generation
defect left some of its declarations one level too deep inside their namespace
(`GeneralRelativity.Linearized.GeneralRelativity.Linearized.*`). The accepted
theorems above use the corrected bundle, in which every name is declared at the
depth its module gives it.

### The corrected trace identity, published and proved

The trace side of T31 is closed. The inverse metric derivative is a platform target now, and the
trace identity is stated with a hypothesis that actually implies it.

- `WeakCosmicCensorship.pd3_ginv3` (`4652d5ed`), `Proved` by submission `541b82a1`.
- `WeakCosmicCensorship.trace_derivative3_symm` (`d579d2e5`), `Proved` by submission `b4a19d37`; the
  old `trace_derivative3` (`d35af1ab`) is deprecated, because its hypothesis is
  symmetry of `h` at the point only and the identity fails for a field that is symmetric at the
  point but varies antisymmetrically nearby.
- Library: `Gravitation/WeakCosmicCensorship/TraceDerivative.lean` holds `pd3_sum` and
  `trace_derivative3`, both in the required module-doc shape and imported in sorted position;
  `lake build Gravitation` completes (20 091 jobs) and the only axioms are `propext`,
  `Classical.choice` and `Quot.sound`.
- `Solutions/Sol_WeakCosmicCensorship_trace_derivative3_symm.lean` is the standalone proof, 420
  lines: matrix-inverse differentiability, metric compatibility, `pd3_ginv3`, the inverse-metric
  Christoffel identity and the trace identity, with the private helpers copied because the platform
  preamble carries only `Definitions`.

The platform now holds 66 `WeakCosmicCensorship` targets, 57 `Proved` and 9 `Open`.  The four
bridge lemmas of the T31 assembly are closed --- `riemann_pullback_eq_connD_values`,
`riemann_derivative_contraction`, `riemann_quadratic_contraction` and `riemann_bianchi`, the last
three as submissions `e8f6fd0e`, `307d65ba` and `01240ce9` --- so what is left on the platform is:
the two identities, `prove2me:WeakCosmicCensorship.gauss_curvature_lowered_c3` and
`prove2me:WeakCosmicCensorship.codazzi`; the two constraint assemblies,
`prove2me:WeakCosmicCensorship.gauss_codazzi_constraints` and its `_smooth` form; five large
statement targets of the mission; and the two chart-calculus lemmas `pd_comp` and `jac_comp`,
which were accepted as `a530ad87` and `e4f5f3c5` from the proofs already in `ChartCalculus.lean`. First-pair antisymmetry of
the lowered Riemann tensor -- the largest open obligation apart from the constraint assembly -- and
the `\partial\Gamma` expansion it rests on are both proved, so the open targets are now the Gauss
and Codazzi equations in coordinates, the Bianchi identity and the three large statement targets.
Two further targets are deprecated: `riemannLower_antisymm_first` (`5c5c7315`) and
`riemannLower_antisymm_first_symm` (`97d9979e`).

### The four-dimensional metric-compatibility batch

Three more small targets were published and proved in one batch, each the four-dimensional
counterpart of a three-dimensional lemma already in the library, and each accepted on its first
submission:

| target | id | submission | statement |
| ------ | -- | ---------- | --------- |
| `WeakCosmicCensorship.sum_christoffel_mul_metric` | `21257140` | `2660cfa4` | $\sum_e \Gamma^e{}_{ab}\,g_{ec} = \tfrac12(\partial_a g_{cb} + \partial_b g_{ac} - \partial_c g_{ab})$ |
| `WeakCosmicCensorship.christoffel_symm` | `59239169` | `01b937b3` | $\Gamma^k{}_{ij} = \Gamma^k{}_{ji}$ from symmetry of the field |
| `WeakCosmicCensorship.pd_metric_eq_christoffel` | `dd363449` | `84c96226` | $\partial_a g_{bc} = \sum_e \Gamma^e{}_{ab}\,g_{ec} + \sum_e \Gamma^e{}_{ac}\,g_{be}$ |

The proofs are section B of `Gravitation/WeakCosmicCensorship/MetricCompatibility.lean`, beside their
three-dimensional analogues, and the standalone copies are `Solutions/Sol_WeakCosmicCensorship_sum_christoffel_mul_metric.lean`,
`Solutions/Sol_WeakCosmicCensorship_christoffel_symm.lean` and
`Solutions/Sol_WeakCosmicCensorship_pd_metric_eq_christoffel.lean`. The first needs only
invertibility and symmetry at the single point, since every derivative it mentions is already one of
the derivatives inside `christoffel`; the other two need symmetry of the *field*, for the reason
recorded under `trace_derivative3_symm`. `pd_metric_eq_christoffel` also closes a documentation
defect: the module doc of `MetricCompatibility.lean` had claimed that the four-dimensional statement
"exists in the chart calculus", and it did not.

### The `\partial\Gamma` expansion and first-pair antisymmetry, proved

The second-derivative identity is now proved in the chart's own derivative, together with the
antisymmetry it implies. The plan recorded here earlier was to transfer the generic
`Gravitation.Bianchi` result through a `lineDeriv`-versus-`fderiv` bridge; that bridge turned out to
be unnecessary, because a prove2me submission is checked standalone against `Definitions` and Mathlib
only, so the generic lemma could not be imported anyway. The proof is written directly in `pd`, and
the library keeps the same proof, so the two sides agree lemma for lemma:

| lemma | statement | file |
| ----- | --------- | ---- |
| `pd_pd_g_expansion` | $\partial_p\partial_q g_{\alpha\sigma}$ in terms of $\partial\Gamma$ and $\Gamma\Gamma$ | `Symmetry.lean` |
| `cubic_cross_one`, `cubic_cross_two`, `cubic_swap_one`--`cubic_swap_four` | the index exchanges of the quadratic terms (private) | `Symmetry.lean` |
| `riemannLower_add_expansion` | $R_{abcd} + R_{bacd}$ in the shape the commutator produces | `Symmetry.lean` |
| `riemannLower_antisymm_first_c2` | $R_{abcd} + R_{bacd} = 0$ | `Symmetry.lean` |

The expansion needs `hdet` at every point, which the antisymmetry statement supplies from its inverse
hypothesis through `isUnit_det_of_inverse`: the hypothesis is
`\sum_a ginv g y a m * g y a j = \delta_mj`, i.e. the transpose of the inverse metric times the metric
is the identity, so `det (g y)` is a unit. `MetricCompatibility.lean` also gained
`pd_metric_eq_christoffel_nhds`, metric compatibility as an identity of functions on a neighbourhood,
which is what lets the inner `pd` be replaced inside the outer one; `ChartCalculus.lean` gained
`pd_add`, `pd_sub`, `pd_sum` and `pd_congr_nhds`, the linearity rules the product rule was missing.

The proof is split along its two independent halves rather than left as one long argument: the
commutator of the mixed second derivatives is expanded once (`pd_pd_g_commutator_expansion`), the
antisymmetrised Riemann tensor is expanded once (`riemannLower_add_expansion`), and the theorem is the
six-line comparison of the two. The six quadratic-term exchanges are private lemmas because each is
an independent index computation.

On the platform, `riemannLower_antisymm_first_c2` (`f0763e57`) is proved by submission `dab1ef0c`,
accepted on its first attempt, and the expansion is published as a target of its own,
`pd_pd_g_expansion` (`40ef29e1`), whose proof is submission `3f253d86`, accepted. Both artefacts are
in the repository: `Solutions/Sol_WeakCosmicCensorship_riemannLower_antisymm_first_c2.lean` and
`Solutions/Sol_WeakCosmicCensorship_pd_pd_g_expansion.lean`, the latter 353 lines because the platform
preamble carries only `Definitions`, so the chart calculus, metric compatibility and the expansion all
have to be reproduced inside it. Keeping the expansion as its own target follows the rule that the
remaining T31 work is published in small obligations.

Two process lessons are recorded here because they cost submissions. The first expansion submission
was rejected with `WA` and the message `expected token` although the file compiled locally: the
solution declared a helper with the target's own name, which the platform's checker trips over, so
solution files now leave the target name to the platform and declare only `solution`. A later attempt
was sent from a file that no longer compiled, because a rename had not been propagated to its uses
and the gate was a text grep instead of the compiler's exit status. Every submission is now gated on
two compiles that must both return `rc = 0`: the solution file, and a check file built from the
platform's *stored* formal statement in which the theorem is renamed `_check` and the `sorry` is
replaced by the application of `solution`. The second check is the one that establishes the submitted
term has the published type, which a green compile of the solution file alone does not.

### A small chart-calculus target published alongside

`WeakCosmicCensorship.pd_pd_comm` (`308f056f`) is published as its own target: the four-dimensional
mixed-partial identity `∂_a ∂_b f = ∂_b ∂_a f` for a `C^2` scalar field, which is the input of the
`∂Γ` expansion needed for antisymmetry of the Riemann tensor in its first pair. The library proof in
`ChartCalculus.lean` is packaged as `Solutions/Sol_WeakCosmicCensorship_pd_pd_comm.lean` and the
submission `2a48a150` was accepted. Keeping it as a separate target follows the rule that the remaining T31
work is published in small obligations rather than in one long statement.

### The lowered three-dimensional Riemann tensor, published and proved

`WeakCosmicCensorship.riemann3_lowered_firstKind` (`49b0fab1`) is published as its own target under
the small-obligation rule, and submission `a967a44e` was accepted; the artefact is
`Solutions/Sol_WeakCosmicCensorship_riemann3_lowered_firstKind.lean`.  The statement is the
intrinsic half of the Gauss equation: for a metric field symmetric as a function of the point,
writing $\Gamma_{pqr} = \sum_e \Gamma^e{}_{pq} h_{er}$ for the symbol of the first kind,

$$\sum_e h_{ae} R^e{}_{bcd} = \sum_e h_{ae}\big(\partial_c \Gamma^e{}_{bd} - \partial_d \Gamma^e{}_{bc}\big)
  + \sum_e \Gamma_{eca} \Gamma^e{}_{bd} - \sum_e \Gamma_{eda} \Gamma^e{}_{bc}.$$

The proof is short for a reason worth recording: the derivative part is a literal lowering of the
$\partial\Gamma$ part of `riemann3`, so the content is entirely in the quadratic part, and there the
metric absorbed into the second-kind symbol is exactly the first-kind symbol.  Two symmetry facts
close it — `christoffel3` is symmetric in its lower pair as a *function* of the point, which lets the
derivative arguments be reordered, and the first-kind symbol is symmetric in its first pair, which
lets the contraction be matched index by index.  The library home is
`Gravitation.WeakCosmicCensorship.InitialData`, which gains `firstKind3`, `christoffel3_symm` and
`sum_riemann3_mul_metric_eq_firstKind3`; the proof there is the same, with `IsSymmetric3` supplying
the hypothesis.

Two independent checks support the statement before publishing.  A four-dimensional exact checker
verifies the published Gauss identity to $6.7\times10^{-16}$, $3.3\times10^{-16}$ and
$1.0\times10^{-15}$ at three points of a curved polynomial ambient metric with a curved spacelike
immersion, and the Codazzi identity to $2.4\times10^{-16}$, $3.5\times10^{-16}$ and
$2.9\times10^{-16}$; on a flat ambient metric the intrinsic curvature reproduces the theorema
egregium to $1.1\times10^{-18}$.  These supersede the $10^{-6}$ ledger entries.  Three defects in the
checker were found and fixed before the numbers were believed, each of which had produced a
plausible wrong answer: the Jacobian used for the tangent frame was not the derivative of the
immersion (a missing term made the second fundamental form asymmetric by four percent and broke
both identities); the induced metric was differentiated by complex step inside a
`christoffel` computation that was itself complex-stepped, so the perturbation vanished silently
(the induced metric derivative is now analytic); and Codazzi was evaluated with a pointwise normal
instead of a normal *field*, which is invalid because $\partial k$ appears — the pointwise normal
gives a fifty-seven percent error there while being harmless for Gauss.

### T30 and T31 split into publishable targets

Both rows are statements that no single proof will close. They are split here into targets that are
each worth stating on their own, so that a proof of any one of them is a proof in its own right.
The split records, for each target, what it needs and whether that is already available; targets
marked *proposed* have not been published yet, and their statements have not all been compiled.

Status update on the six-obligation table above: three of the six are now proved —
`riemannLower_antisymm_first_c2` (`f0763e57`), `scalar_contraction_lowered3` (`003512fb`) and
`einstein_vacuum_contractions` (`ea0d4d3f`) — while `gauss_curvature_lowered` (`0283a848`) and
`codazzi` (`bf4f9519`) remain open. `trace_derivative3` (`d35af1ab`) is deprecated in favour of
`trace_derivative3_symm` (`d579d2e5`), which is proved; its statement file
`Theorems/Thm_WeakCosmicCensorship_trace_derivative3.lean` is kept only as a marked record of the
withdrawn statement and is not an obligation.

#### T31, `gauss_codazzi_constraints_smooth`

The five open pieces of the assembly are split further. Two are now proved.

| # | target | status | needs |
| - | ------ | ------ | ----- |
| G1 | `WeakCosmicCensorship.pd3_christoffel_comp` (`9e50e67b`) | **proved**, submission `3583afe3` | nothing; the chain rule for the ambient symbol along the slice, proved from the Fréchet chain rule |
| G2 | `WeakCosmicCensorship.pd3_christoffel_deriv_pair` (`73a8592a`) | **proved**, submission `f1cf9f0a` | two instances of G1; the derivative half of the ambient Riemann tensor pulled back to the slice |
| G3 | `WeakCosmicCensorship.riemann3_lowered_firstKind` (`49b0fab1`) | **proved**, submission `a967a44e` | nothing; the intrinsic half, with the metric absorbed into the symbol of the first kind |
| G4 | ~~`proposed:WeakCosmicCensorship.gauss_quadratic_frame`~~ | **withdrawn**, see below | `gauss_formula` and `secondFundForm_eq_neg_gip`, both proved in the workspace but not yet promoted to the library; identifies the quadratic ambient part with $k_{ac}k_{bd} - k_{ad}k_{bc}$ |
| G5 | `proposed:WeakCosmicCensorship.gauss_curvature_lowered_from_parts` | proposed | G2, G3 and G4; the assembly that would close `0283a848` |
| C1 | `proposed:WeakCosmicCensorship.pd3_secondFundForm_comp` | proposed | `pd3_inducedMetric` and the smooth normal field of `SmoothDevelopment`; the derivative of the second fundamental form along the slice |
| C2 | `proposed:WeakCosmicCensorship.codazzi_normal_term` | proposed | C1; the ambient Riemann tensor with its normal index contracted, matched against the antisymmetrised slice derivative of $k$ |
| C3 | `proposed:WeakCosmicCensorship.codazzi_from_parts` | proposed | C2; the assembly that would close `bf4f9519` |
| A1 | `proposed:WeakCosmicCensorship.constraints_from_gauss_codazzi` | proposed | G5 and C3; the double contraction giving the Hamiltonian constraint and the divergence giving the momentum constraint |

A direct bridge written as `pd3 (connD)` is not available at the target regularity.  `connD` already
contains second derivatives of the embedding, so differentiating it needs `ContDiffAt 3`, while
`gauss_curvature_lowered` assumes only `ContDiffAt 2`.  The C3 derivative computation is checked in
the workspace (`T31BridgeProof.lean`: `proposed:pd3_connD_sum` and `proposed:pd3_connD`), but it is not a step toward
G5.  The C2 assembly must keep `connD`, `Wmat` and the first derivatives of the Jacobian separate and
use `gauss_formula` algebraically, without differentiating `connD`.

The C2 bridge is formulated in the workspace as three smaller objects rather than one four-index
identity (`T31BridgeC2Parts.lean`): `riemann_derivative_contraction` for the two `∂Γ` terms,
`riemann_quadratic_contraction` for the two `ΓΓ` terms through `Wmat`, `connD` and
`pd3 jac34`, and `riemann_pullback_eq_connD_values` for their assembly.  The split is specifically to avoid the
heartbeat blow-up of the monolithic goal.  In the workspace `riemann_derivative_contraction` is
proved in `T31DerivFull.lean` (no `sorry`), built from `T31Calc`, `T31DerivProof` and
`T31SumOrder`.  For the quadratic half, `connD_sub_pd3` cancels the chart derivatives and
`quadratic_rhs_matrix` rewrites the whole right-hand side to
`Jᵀ g ((W_c W_d - W_d W_c) J)`.  The matching left-hand side is now proved as well
(`T31QuadraticLhs.lean`): the two Jacobian columns are contracted against the two Christoffel
products directly (`sum_jac_christoffel`, and `sum_jac_christoffel_sub` for the difference) rather
than by reordering the raw six-index sums, which is what a `simp`-only attempt could not do
because the two sides differ by a coordinate permutation.  `quadratic_lhs_entry` then reduces
the whole left-hand side to an entry of `g (W_c W_d - W_d W_c)`, and `quadratic_lhs_matrix`
finishes with `sum_mul_jac34`.  `riemann_quadratic_contraction` follows from
`quadratic_lhs_matrix` and `quadratic_rhs_matrix` by associativity of the matrix product, and
`riemann_pullback_eq_connD_values` is the assembly: `riemannLower` is expanded into its
derivative and quadratic parts, each closed by its half, and the two outer sums are combined.
`T31BridgeC2Parts.lean` now has no `sorry`; the whole chain still needs `ContDiffAt 2` only.

**The quadratic half of G5, in frame form.** With the pullback bridge published, the only algebraic
content G5 still lacks is the identification of the quadratic ambient part with the slice quadratic
part and the second fundamental form: for the two ambient covariant derivatives of the frame, the
ambient pairing `gip g (connD c a) (connD d b)` is the induced-metric pairing of the two slice
Christoffel columns minus the product of the two second fundamental form entries. The route is short
and uses only published lemmas: the vector form of `gauss_formula` writes each `connD` as a frame
combination plus `k` times the normal, the cross terms vanish by the normal-orthogonality hypothesis,
the normal-normal term is minus the product of the two entries by `hunit`, and the frame-frame term is
`inducedMetric` by `inducedMetric_eq_mul`; the pairings in the frame are `connD_gip_jac` and
`secondFundForm_eq_neg_gip`. That identity is now proved in the library as
`Gravitation.WeakCosmicCensorship.GaussQuadratic`, eight declarations with no `sorry` and the same
three axioms as the rest of the tree: the bilinearity and symmetry of the pairing, the orthogonality
of the normal to every frame column, the pairing of a vector against the span of the frame, the
identification of two frame columns with the induced metric, and the quadratic identity itself,
`gip_connD_connD`. What made it short was entirely a matter of formulation: the direct attempt
reindexed sums by hand and hit elaboration walls, while the proof that goes through the vector form
of `gauss_formula` and stays at the level of pairings closes in a few dozen lines. Nothing there is
differentiated, so it holds at `ContDiffAt ℝ 2`, which is what the Gauss-curvature target assumes.
G5 is now assembly: the derivative half is the bridge, this is the quadratic half, and what remains
is to contract the two against `riemann3_lowered_firstKind`.

The first two published targets of this split report back, and both are now proved.  `development_isometry_witness_comp` is **accepted** (`120b916f`); `gauss_formula` (`2fef576b`) and `gauss_relation` (`818ea4c1`) were accepted after one diagnostic detour.  Their first submissions came back WA with `expected token` / ``Unknown identifier `WeakCosmicCensorship.<name>` `` / ``Unknown constant `_check` `` instead of a type mismatch, and the cause was in the file, not in the platform: the solutions redeclared `connD` and `connDMat`, which the target's `preamble` already supplies through `Definitions.Def_wcc_connD`, so the platform's `_check` block could not resolve the target and reported the failure as a parse error.  The fix is to import that module and delete the two local definitions, which are the same code; nothing else changed.  Two experiments settled the upload contract: `GET /submissions/:id/solution` returns the file unchanged, and compiling a stored header-free body on its own reproduces its CE error list line for line (`10`, `14`, `21`, `31`, ...), so the verifier compiles the upload **standalone** -- it prepends neither the `preamble` nor any import, which is why `references/prove.md` asks for a self-contained solution.  An 88 KB probe file and a 300-byte one receive the same type mismatch, so upload size is not a factor either.

G1 is the smallest honest unit of the ambient half and is published first, because everything else on
this list multiplies two of its instances and then contracts. It is also a useful test of the
granularity: it is a one-line frame, so the value of publishing it lies entirely in fixing the
statement and its hypotheses, not in the proof.

#### T30, `prove2me:choquet_bruhat_geroch`

The target asks for a maximal development of every asymptotically flat data set, unique up to a
smooth isometry fixing the slice. Its predicate `IsMaximalDevelopment h k D` is *defined* as: every
other development `D'` of the same data admits a map into `D` that is injective on the domain of
`D'`, smooth
there, fixes the slice, and preserves the metric. The existence half is a theorem of PDE theory —
the maximal globally hyperbolic development of given data — and is not decomposable into statements
provable with the current library, so it is recorded as one undivided open obligation rather than
pretended to be several. The uniqueness half does decompose.

| # | target | status | needs |
| - | ------ | ------ | ----- |
| U1 | `WeakCosmicCensorship.development_isometry_witness_self` (`538786be`) | **proved**, submission `d2705347` | `jac` of the identity; the identity is a witness for `D' = D`, which shows the five clauses of the predicate are simultaneously satisfiable and guards against a vacuous definition |
| U2 | `WeakCosmicCensorship.development_isometry_witness_comp` (`9a529f42`) | **proved**, submission `120b916f`, PENDING | the Fréchet chain rule for `jac`; witnesses compose, giving transitivity |
| U3 | `WeakCosmicCensorship.development_normal_sign` (`24f08e35`) | **proved**, submission `184272fd` | linearity of `secondFundForm` in the normal; if `n` witnesses the induced development then so does `-n`, and $k$ changes sign — this is the defect that forced `SmoothDevelopment`, and stating it makes the correction a theorem rather than a remark |
| U4 | `WeakCosmicCensorship.smoothDevelopment_to_development` (`2359b257`) | **proved**, submission `7cd194cb` | nothing beyond the two structures; every `SmoothDevelopment` is a `Development`, which is what lets T30 and T31 be compared at all |
| U5 | `proposed:WeakCosmicCensorship.development_local_uniqueness` | proposed | analytic input not in the library: two vacuum developments of the same data agree on a neighbourhood of the slice |
| U6 | `proposed:WeakCosmicCensorship.choquet_bruhat_geroch_existence` | **not decomposable now** | the existence of the maximal development itself; waiting on PDE existence, not on further splitting |

U3 and U4 are the two that earn their place: U4 is the bridge without which the two rows cannot be
related, and U3 converts a recorded defect into a statement. U1 is cheap but worth its own target
because a definition of the form "for every `D'` there exists an isometry" is exactly the shape that
can be vacuously true, and a witness for `D' = D` is the smallest check that it is not.

### G1, G2, U1 and U4: the split's first four targets, proved

The two follow-up targets of the T31 split and the two structural targets of the T30 split are now
published and accepted, each through the stored-statement gate:

| target | id | submission | solution artefact |
| ------ | -- | ---------- | ----------------- |
| `pd3_christoffel_deriv_pair` | `73a8592a` | `f1cf9f0a` | `Solutions/Sol_WeakCosmicCensorship_pd3_christoffel_deriv_pair.lean` |
| `development_isometry_witness_self` | `538786be` | `d2705347` | `Solutions/Sol_WeakCosmicCensorship_development_isometry_witness_self.lean` |
| `smoothDevelopment_to_development` | `2359b257` | `7cd194cb` | `Solutions/Sol_WeakCosmicCensorship_smoothDevelopment_to_development.lean` |

The chain rule that these build on is no longer confined to the scratch workspace:
`pd3_comp` is now in `Gravitation.WeakCosmicCensorship.ChartCalculus` with its entry in the key
results, so G2 onward can be developed in the library rather than in a package that shadows it.

U4 had to be restated before it could be published, for a reason worth recording: `Development h k`
is a structure in `Type`, not a `Prop`, so "every smooth development is a development" cannot be a
theorem. The published form is the proposition that every smooth development *yields* a development
with the same region, metric, embedding and time function,
`∃ D' : Development h k, D'.U = D.U ∧ D'.g = D.g ∧ D'.ι = D.ι ∧ D'.T = D.T`,
which is what the comparison actually needs; the proof is the structure literal and four `rfl`s.
U1 likewise was published as `development_isometry_witness_self` — an existential witnessing the
body of `IsMaximalDevelopment` at `D' = D` — rather than a statement about a bare `id` function, so
that the statement recorded on the platform is the one the predicate demands. Proving it needed the
Jacobian of the identity to be the identity matrix, which is `pd` of a coordinate projection plus
`ContinuousLinearMap.fderiv`; it is the only real computation in these four.

### U3 proved, G4 withdrawn, and the bottom of the Gauss-formula chain promoted

`WeakCosmicCensorship.development_normal_sign` (`24f08e35`, submission `184272fd`, artefact
`Solutions/Sol_WeakCosmicCensorship_development_normal_sign.lean`) is the T30 defect turned into a
theorem: if a field $n$ is unit timelike and orthogonal to the slice, then so is $-n$, while the
second fundamental form changes sign, so the pointwise existential of the induced development
determines $k$ only up to a pointwise sign. The proof is that the ambient inner product is even in
both arguments and that `secondFundForm` is linear in the normal, entrywise through the defining
sum. Note the name: the published target is `development_normal_sign`, not the
`proposed:development_secondFundForm_sign` of the split table, because the statement has to carry the
preserved clauses as well as the reversal to say anything the defect needs.

**Correction to the split: G4 is withdrawn.** It was described there as "the quadratic ambient part
identified with $k_{ac}k_{bd} - k_{ad}k_{bc}$", and that description is wrong. The Gauss equation
says the *whole* ambient Riemann tensor equals the intrinsic Riemann tensor plus that quadratic
term; it does not say that the $\Gamma\Gamma$ part of the ambient tensor is that term. The two
cannot be equated: in a chart whose Christoffel symbols vanish at the point of the slice, the ambient
quadratic part is zero while $k_{ac}k_{bd} - k_{ad}k_{bc}$ generally is not. So there is no honest
standalone statement here, and G5 keeps the identity whole. This is the second split item to be
corrected rather than published (the first being U4's `Type`/`Prop` mismatch), and both were caught
by trying to state the target rather than by discovering the problem after publication.

**The Gauss-formula chain, promoted as far as it is self-contained.** G5 needs `gauss_formula` in the
library, and that lemma sits on about twenty workspace lemmas (`frameMap`, `frame_span`,
`inverse_eq_frame_decomposition`, `ginv_eq_inducedMetric_sub`, `Wmat`, `pd3_metric_matrix`,
`connD_unfold`, `connD_symm`, `gauss_secondFundForm`, `inducedMetric_isUnit_det_slice`,
`christoffel3_contract`, `gauss_relation`, ...). The bottom of that chain is now in
`Gravitation.WeakCosmicCensorship.Spacetime`, which builds with no errors: `connD`, `connDMat`,
`secondFundForm_eq_connD` and `secondFundForm_eq_neg_gip`, with key-results entries. The rest is a
port, not a proof, and is the precondition for stating G5 in the library; nothing of it has been
done beyond these four.

### The Gauss-formula port is a reconciliation, not a copy

The rest of the chain was drafted as `Gravitation.WeakCosmicCensorship.GaussFormula` and did not
build; it now sits in `.scratch/GaussFormula_draft.lean`, outside the library glob, and the library
still builds (`Spacetime`, `ChartCalculus` both return `rc = 0` with nothing importing the draft).
The reason is worth recording, because it is the reason this is not a mechanical copy: the library
and the Prove2me workspace state the same lemmas over **different hypotheses**, and the ported
blocks call the library versions.

- `christoffel_symm` in the library takes a global symmetry hypothesis `∀ z a b, g z a b = g z b a`;
  the workspace version takes `IsSpacetime U g` together with `ι x ∈ U`. Porting needs a bridge
  `christoffel_symm_slice` proved from `metric_symm` and `pd_congr`.
- `pd_metric_eq_christoffel` in the library takes `IsUnit ((g x).det)`; the workspace version takes
  `IsSpacetime U g` and the membership. The bridge is `isLorentzianMatrix_isUnit_det`, which is
  exactly what the draft now supplies, but every call site has to be rewritten to pass the
  determinant hypothesis instead of the spacetime one.
- `pd_congr` is called `pd_congr_nhds` in the library.
- `pd3_metric_eq_christoffel` in the library is the lemma about the *induced* metric
  (`pd3_metric_eq_christoffel3`); the ambient-composed version the chain needs does not exist there
  and has to be carried along.

There is a second, separate obstacle: the library uses Lean's `module` system, and in a `module` file
instances from `Mathlib` that are not marked `public` are not unfolded, so instance search for
`HAdd (Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 4 → ℝ)` fails inside the drafted proofs (`Real.instAdd` is
reported as "not exposed"). The draft therefore uses plain `import`, which builds, but that departs
from the convention of every other file in the package, so the choice has to be made deliberately.

Nothing of C1 was attempted. Its published statement would have to avoid `connD` — which exists only
in the workspace, not in `Definitions`, so it is invisible to the platform preamble — and would need
the same derivative expansion the draft is meant to supply.

### T31: the slice metric-compatibility base packaged

`WeakCosmicCensorship.pd3_metric_eq_christoffel` is the ambient metric-compatibility identity along a
slice,

```
pd3 c (fun y => g (ι y) a b) x
  = ∑ E, (∑ F, christoffel g F E a (ι x) * g (ι x) F b
        + ∑ F, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c,
```

and is the first base lemma of the G5 Gauss-formula chain. The library proof lives in
`gravitation/Gravitation/WeakCosmicCensorship/GaussFormula.lean`; it splits into
`metric_symm`, `isLorentzianMatrix_isUnit_det`, the region-local metric compatibility
`pd_metric_eq_christoffel_local`, and the chain rule `pd3_comp`. The standalone solution is
`Solutions/Sol_WeakCosmicCensorship_pd3_metric_eq_christoffel.lean`; it compiles against the
platform's `Definitions` in `../prove2me_workspace`, and a check file replacing the target's
`sorry` by `solution` also compiles there (rc = 0, no warnings). The target is prepared but has no
prove2me id yet: it must be published and then submitted, as with G1-G3.

Why this shape: the library's four-dimensional `pd_metric_eq_christoffel` assumes symmetry of the
metric as a global function, while `IsSpacetime` supplies it only on the open region `U`. The
region-local version is the bridge, and it is kept separate so the Gauss-formula port does not
repeat the hypothesis rewrite at every call site. Heartbeats stay at 400000; no long proof is
carried in one block.


### T31: the first four small targets are published in dependency order

The Gauss-formula chain is being published from its base upward, one statement at a time, rather
than as part of the G5 assembly.  The first independent targets are:

| target | role | status |
| --- | --- | --- |
| `WeakCosmicCensorship.pd3_pd3_comm` | three-dimensional Clairaut, for the symmetry of the embedding's second derivatives | published `bf73686f-1424-543c-80b9-515e51709233`; submission `d18d31ab-91b3-40eb-af4c-72886f97aeb4` pending |
| `WeakCosmicCensorship.pd3_jac34_comm` | mixed slice derivatives of the Jacobian, the input to `connD_symm` | published `1460d175-9139-5f48-a467-b221ef54418f`; submission `215fdbfd-3e35-45dc-bb1f-488b8b270bbf` pending |
| `WeakCosmicCensorship.metric_symm` | pointwise symmetry of a Lorentzian metric, the input to the Christoffel symmetry | published `b7475a41-4721-5b13-b874-dfd12edf10d5`; submission `7a138626-e8f5-47cb-9a27-746f374d0b48` pending |
| `WeakCosmicCensorship.connD_symm` | symmetry of the covariant derivative of the Jacobian | published `1858589b-a15f-57ad-9d42-32080466bd52`; submission `3cf18270-71d3-4c39-ba22-d3f71219665b` pending |
| `WeakCosmicCensorship.pd_comp` | four-dimensional chart chain rule, the base of `jac_comp` | target publish job `4deae3e4-0a14-4f85-8351-40a70a41aa07` |
| `WeakCosmicCensorship.jac_comp` | Jacobian of a composition, the metric clause of U2 | target publish job `314f1bf6-cddb-4356-a832-42dbe501fe52` |
| `WeakCosmicCensorship.development_isometry_witness_comp` | U2: isometry witnesses compose, giving transitivity of the maximal-development comparison | published `9a529f42-7564-57a1-94bf-70c4cbbfcc61`; submitted `120b916f-a485-4b3b-a366-240c111550bb` pending; gate PASS |
| `WeakCosmicCensorship.gauss_formula` | the pointwise Gauss formula: the covariant derivative of the Jacobian splits into the induced connection and the second fundamental form | published `2eb69f4e-c56c-59d4-8d83-932a538b49f5`; submitted `4e82271c-9a80-4714-9f15-b79676ceaaa4` pending; gate PASS |
| `WeakCosmicCensorship.gauss_relation` | the contracted Gauss relation, one step below the formula | published `01f97511-0f5b-522c-b019-770bff3df3ba`; submitted `0f8522ea-ed53-4a29-90e9-f3293e2d78d7` pending; gate PASS |
| `WeakCosmicCensorship.christoffel_symm_slice` | Christoffel symmetry on the open spacetime region, bridging `IsSpacetime` to the global-symmetry lemmas | published `a0415d5f-8eb7-5332-9783-8b928599f8f7`; submission `c32a68b8-b90b-4d29-9d69-f52b25728ce5` pending (earlier `d26bd62d` superseded) |
| `WeakCosmicCensorship.pd_metric_eq_christoffel_local` | metric compatibility at a point of the spacetime region | published `b5806849-c0e3-5e12-be75-c636afa467fc`; submission `181edcac-704b-4a83-80e8-552f5585831e` pending (earlier `9856b63a` superseded) |
| `WeakCosmicCensorship.pd3_metric_eq_christoffel` | the same identity along an embedded slice, by the chain rule | published `7bb4c34e-b284-538c-b8ef-563ea8df7a33`; submission `a50308e5-c6bb-465a-86e5-e8cdef2f3941` pending (earlier `c0abaa9a` WA, superseded) |

The library homes are `Gravitation.WeakCosmicCensorship.ChartCalculus` (`pd3_pd3_comm`) and
`Gravitation.WeakCosmicCensorship.GaussFormula` (the others, with their private bridges).  The
three platform layers are kept separate: `Definitions/` holds the importable bundles
(`wcc_spacetime`, and now `wcc_connD`), `Theorems/` holds the `sorry` statements, and `Solutions/`
holds the `theorem solution` proofs.  Each solution and its `sorry`-replacement check file compile
in `../prove2me_workspace` with rc = 0.  Every solution declares `theorem _root_.solution`: the
verifier resolves the root name, so a `theorem solution` inside `namespace WeakCosmicCensorship`
defines the wrong name and is rejected.  `connD_symm` is prepared but is not submitted until
`wcc_connD` is published, because a target may only import definitions the platform already has.

## 8. The Kaluza–Klein programme

The series' next physics direction is the hypothesis that four-dimensional
Yang–Mills is the gauge sector of a higher-dimensional Einstein theory.  The full task statements, conventions, stop/go conditions and the 45-unit
subtask ledger are in [`docs/Kaluza-Klein-Tasks.md`](Kaluza-Klein-Tasks.md); the
K-ledger is repeated here so that the workstream appears in the one live list.

These tasks are outside T1–T31 and do not change their order.  All are open.

| Id | Missing | Closing statement | Depends on |
| --- | --- | --- | --- |
| K1 | KK metric algebra | The block metric kkMetric g A φ has the stated inverse and determinant, and the coordinate shift $y^a\mapsto y^a+\lambda^a(x)$ sends $A^a{}_\mu\mapsto A^a{}_\mu+\partial_\mu\lambda^a$ | — |
| K2 | Abelian KK reduction | For $d=1$, the five-dimensional vacuum Einstein equations for kkMetric are equivalent to the four-dimensional Einstein–Maxwell equations together with the scalar equation | K1 |
| K3 | Nonabelian KK reduction | For a compact group $K$, the $D$-dimensional scalar curvature of the bundle metric decomposes as $R_D=R_4-\tfrac14 F^a_{\mu\nu}F^{a\mu\nu}+\text{(radion terms)}$, with the coefficient fixed by the internal normalisation | K1 |
| K4 | Six-dimensional $S^2$ reduction | Pure six-dimensional Einstein gravity on $M^4\times S^2$ reduces to four-dimensional Einstein–Yang–Mills with gauge kinetic matrix of rank two | K3 |
| K5 | Unwarped gauge zero mode | On a product background $M^4\times K$, the four-dimensional gauge field is a zero eigenmode of the linearised Einstein operator, so unwarped KK does not give the Yang–Mills sector a positive mass | K1 |
| K6 | Warped gap criterion | For a specified warped background, the gauge KK modes reduce to a one-dimensional Schrödinger problem, and the spectrum has a positive bottom exactly when the associated quadratic form is coercive | K5 |
| K7 | Coupling normalisation | $1/g_4^2=\operatorname{Vol}(K)/g_D^2$ and $M_{\mathrm{Pl}}^2=M_D^{D-2}\operatorname{Vol}(K)$ for the normalisation of K1 | K3 |

K1 and K5 start together.  K5 is the stop/go gate: if the unwarped gauge field
is unavoidably massless, the programme must add warping or a confining
background before it can address the mass gap.  K6 is the first such model, and
it is a criterion for a specified background rather than a claim about all
compactifications.  K4 and K6 are independent of each other once their inputs
are available.

## 9. The other bridge programmes

The same treatment is given to the three remaining bridges.  Each has a parent
ledger here, a detailed task document, and a subtask ledger with 16–18 units.
All items are open.  The order inside each programme is the order in the
document; the stop/go gate is always the last task.

### 9.1 Einstein–Cartan

Detailed statements and 18 subtasks:
[`docs/Einstein-Cartan-Tasks.md`](Einstein-Cartan-Tasks.md).

| Id | Missing | Closing statement | Depends on |
| --- | --- | --- | --- |
| EC1 | Torsion decomposition | Every metric-compatible connection is the Levi-Civita connection plus a contortion, with the stated antisymmetry | — |
| EC2 | Palatini variation | Varying the Einstein–Hilbert action with independent connection gives the torsion equation; torsion vanishes in vacuum | EC1 |
| EC3 | Torsion-squared reduction | The curvature and action split into the Levi-Civita part plus contortion-squared terms, with no internal Yang–Mills kinetic term | EC2 |
| EC4 | Fermion coupling | Integrating out torsion produces a spin–spin contact term, with no internal colour index | EC1 |
| EC5 | Lorentz no-go | The Einstein–Cartan connection is a Lorentz connection, not an internal simple gauge connection; no natural identification exists without an extra bundle map | EC3, EC4 |

### 9.2 Ashtekar

Detailed statements and 18 subtasks:
[`docs/Ashtekar-Tasks.md`](Ashtekar-Tasks.md).

| Id | Missing | Closing statement | Depends on |
| --- | --- | --- | --- |
| A1 | Triad and metric | The densitised triad determines the spatial metric and is invertible on the nondegenerate locus | — |
| A2 | Ashtekar connection | The connection $A=\Gamma+\gamma K$ is defined and has the stated canonical Poisson bracket with the densitised triad | A1 |
| A3 | Constraints | The Gauss, diffeomorphism and Hamiltonian constraints are derived and their algebra is stated | A2 |
| A4 | Curvature and gauge structure | The curvature $F(A)$ is a curvature for the spatial $SU(2)$ frame connection, not an internal colour connection | A3 |
| A5 | Direction no-go | Reconstruction goes from Ashtekar data to a four-dimensional metric; it does not produce an internal Yang–Mills bundle or a mass gap | A4 |

### 9.3 Gauge/gravity

Detailed statements and 16 subtasks:
[`docs/Gauge-Gravity-Tasks.md`](Gauge-Gravity-Tasks.md).

| Id | Missing | Closing statement | Depends on |
| --- | --- | --- | --- |
| GG1 | Holographic dictionary | The bulk metric, boundary operators and two-point prescription are fixed for the model | — |
| GG2 | Holographic mass gap | For a specified hard-wall or soft-wall background, the gauge-mode spectrum has a positive bottom | GG1 |
| GG3 | Wilson-loop area law | For a specified bulk geometry, the holographic Wilson loop is a minimal surface and obeys an area law | GG1 |
| GG4 | Limitation gate | The model is not pure four-dimensional Yang–Mills on $\mathbb R^4$: it has a different asymptotic geometry, a large-$N$/strong-coupling limit, and usually extra fields | GG2, GG3 |
| GG5 | Lattice benchmark | The model's glueball spectrum and string tension are compared with lattice Yang–Mills in a stated parameter range | GG4 |

None of the three programmes enters the dependency order of Section 6 or the
Kaluza–Klein order.  They are parallel investigations, and each stop/go gate is
allowed to close negatively.
