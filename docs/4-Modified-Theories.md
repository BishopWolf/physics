# Modified Theories of Gravity, Formalised

*One standard, sixteen theories, and what each would need*

**Alex Vergara Gil**

3 December 2026

> **Fourth of four accounts.** This account has one goal: to set a uniform
> standard for what counts as a formalised alternative to general relativity,
> to record how far each of the sixteen candidates reaches against it, and to
> say what each would need to be promoted. It is a plan grounded in what
> exists, not a claim that any alternative is a full field theory. The first
> account derives the Einstein field equations for the standard spacetimes, the
> second isolates the initial-value problem, and the third the
> Choquet–Bruhat–Geroch theorem.

---

## Abstract

The library already contains machine-checked material on modified gravity: the
deep-MOND relation and flat rotation curves, the bounded MOG enhancement, the
TeVeS disformal metric, Brans–Dicke and $f(R)$ field equations, chameleon
screening, Einstein–Aether, massive gravity, Kaluza–Klein, Lovelock,
Einstein–Cartan, teleparallel, Nordström, Galileon and PPN parameters. The
depth is uneven. This account sets a uniform standard: a theory counts as
formalised when its action, field equations, parameterised post-Newtonian
limit, degrees of freedom and background cosmology are all machine-checked. It
goes through the alternatives one by one against that standard, records what is
already there and what each needs, and states the verdict criterion. MOND, MOG and TeVeS
now carry stated actions and field equations; the AQUAL Euler-Lagrange residual
is assembled, with its two partial derivatives and the momentum derivative
computed, in a one-dimensional model, but no full derivation from an action is
formalised. No alternative is claimed to be a full theory today.

**Keywords:** modified gravity · MOND · TeVeS · MOG · PPN · formal verification

---

## 1. The goal

The first account says it plainly: Einstein–Cartan, teleparallel, Kaluza–Klein,
Lovelock, Einstein–Aether, massive gravity, PPN, Brans–Dicke/$f(R)$ and
chameleon screening carry their field equations or exact reductions, while
MOND, MOG and TeVeS remain structural, and the Galileon result is
one-dimensional. None is a full nonlinear solution theory, and empirical
strengths and weaknesses are prose, not theorems.

That is a defensible place to stop for an account about general relativity, but it
is not a uniform standard. A reader cannot tell whether MOND fails to be a
field theory or simply has not been written down yet in this development.

That is the gap this account closes. Its single claim is a uniform standard:
for every alternative it states what a formalisation of that theory would have
to contain, measures the existing development against it, and records the
distance without rounding it down. A theory either meets the standard or is
labelled by the criterion it fails; there is no third category in which a name
and a hope substitute for a field equation.

## 2. The standard

An alternative is **promoted** when all of the following are machine-checked
statements about it:

| Criterion | Content |
| --- | --- |
| V1 Action | A Lagrangian density and the resulting field equations, with the matter coupling explicit |
| V2 PPN limit | The post-Newtonian parameters $\gamma,\beta,\alpha_i,\zeta_i$ and their comparison with Solar-System bounds |
| V3 Stability | Degrees of freedom counted, ghosts and gradient instabilities excluded or exhibited |
| V4 Cosmology | Background equations and linear perturbations, with the expansion history recovered |
| V5 Filter | Gravitational-wave speed consistent with GW170817, $\lvert c_{gw}-c\rvert/c<10^{-15}$, where the theory predicts a speed |

V1–V4 are the promotion test; V5 is a filter that a viable theory must pass.
A theory that fails V1 remains a *shadow*; one that passes V1 but not V2–V4 is
*partial*.

## 3. What is already formalised

The series records sixteen alternatives, at the depth each admits.  The
paragraphs below are the record of what is already there, and they are the
starting point for the promotion test of Section 2.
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

The depth is uneven, and the per-theory entries of Section 4 say what each one
carries. Einstein–Cartan, teleparallel,
Kaluza–Klein, Lovelock, Einstein–Aether, massive gravity, PPN, Brans–Dicke/$f(R)$
and chameleon screening carry their field equations or exact reductions; MOND,
MOG and TeVeS remain structural (their full cosmological perturbation theory is
not formalised), and the Galileon result is one-dimensional. None of these is a
full non-linear solution theory, and empirical strengths and weaknesses are
recorded in prose, not as theorems.

## 4. The alternatives

The sixteen candidates are not sixteen independent projects. They fall into
five families, and the theories inside a family share most of the work: the
same PPN dictionary, the same degree-of-freedom count, or the same algebraic
identity does the job for several of them at once. The families are:

| Family | Theories | What they share |
| --- | --- | --- |
| Scalar–tensor | Brans–Dicke, $f(R)$/Starobinsky, chameleon screening, Nordström | one scalar field coupled to curvature or to matter; the conformal frame, the PPN parameters and the fifth-force bounds carry over |
| Vector–tensor and relativistic MOND | TeVeS, MOG/STVG, Einstein–Aether | an extra unit-timelike vector; the Dirac count and the gravitational-wave speed decide viability |
| Higher-curvature and extra-dimensional | Lovelock/Gauss–Bonnet, Kaluza–Klein, massive gravity | the action is built from curvature invariants or a fifth dimension; the generalized Kronecker identities and the factorization of the extra dimension recur |
| Connection-based | Einstein–Cartan, teleparallel/TEGR | the connection is independent of the metric; torsion replaces curvature and the vacuum reduction to general relativity is the test |
| Phenomenological and effective | MOND/AQUAL, Galileon/Ostrogradsky, PPN | a modified force law or a scalar sector whose stability is decided by the degree-of-freedom analysis |

Each entry below states what is formalised now, what promotion needs, and the
current verdict under the standard of Section 2.

Each entry states what is formalised now, what promotion needs, and the current
verdict under Section 2.

### 4.1 MOND

**Now.** The deep-MOND relation, the flat-rotation law and the acceleration
scale. The AQUAL action density
$-(a_0^2/8\pi G)F(|\nabla\phi|^2/a_0^2)-\rho\phi$ and the field equation
$\nabla·[\mu(|\nabla\phi|/a_0)\nabla\phi]=4\pi G\rho$ are stated, with the
interpolating function $\mu(x)=x/\sqrt{1+x^2}$ and the Poisson limit at
$\mu=1$. The weak-field limits $\mu(x)/x\to1$ as $x\to0$ and $\mu(x)\le x$ for
$x\ge0$ are proved.

**Needs.** The interpolating function selected by the action's free function,
lensing without dark matter, and a cosmological background; the one-dimensional
variational theory on a compact interval, including the nonlinear free function,
is now proved from smoothness of the data rather than an abstract parametric
regularity hypothesis.

**Verdict.** V1 stated, with the Euler-Lagrange residual assembled, its two
partial derivatives computed, and stationarity proved equivalent to the field
equation in a one-dimensional model: the field equation makes the first-variation
integral vanish for every endpoint-vanishing test function, and conversely a
`C^3` field whose first variation vanishes for all such test functions satisfies
the field equation (the fundamental lemma). A
finite-graph version computes the first
variation, proves summation by parts, and derives the discrete Euler-Lagrange
equation from stationarity, and the exact quadratic profile on a three-site path
reproduces the Poisson solution. On an interval, integration by parts converts
the first-variation integral into the residual integral when the test function
vanishes at both endpoints; in the Poisson limit the action is differentiable at
zero with derivative the first-variation integral, and the fundamental lemma for
continuous residuals is proved. The exact quadratic profile satisfies the
discrete equation at every interior site of an arbitrary path and converges to
the continuum Poisson solution under grid refinement. The nonlinear density has
the same chain rule for an arbitrary free function, and the nonlinear action is
differentiable under the interval integral whenever the free function is `C^2`,
its derivative is continuous, and the fields and their first derivatives are
`C^1`; the parametric `C^1` hypothesis is derived from these assumptions, not
imposed separately. The discrete residual of a sampled profile is the negative
second difference over $4\pi G$ plus the source; the symmetric second difference
tends to the second derivative for `C^2` profiles, so the normalized residual
converges at fixed sampled sites, and the same Taylor argument with a moving
centre gives the limit at varying sites without any relation between site
convergence and spacing. The whole-line action is differentiated without compact
support, under the standard domination data: integrability at zero, measurability,
and an integrable bound for the parameter derivative on a neighbourhood of zero.
The best developed of the three.

**PPN and degrees of freedom.** See §4.16–4.17.

### 4.2 MOG / STVG

**Now.** The Yukawa-like enhancement
$\Phi=-(GM/r)[1+\alpha(1-e^{-\mu r})]$ and the bounded-enhancement statement.
The gravitational sector of the STVG action — Einstein term, Proca mass term
and scalar potential — and the Proca field equation are also stated.

**Needs.** The massive-vector action, its field equations coupled to the
metric, the PPN parameters, and stability of the vector sector.

**Verdict.** V1 stated (action and Proca equation); PPN, stability and
cosmology absent, so partial.

**PPN and degrees of freedom.** See §4.16–4.17.

### 4.3 TeVeS

**Now.** The disformal physical metric with explicit inverse; the physical
metric is shown to stay Lorentzian for every scalar, and its spatial part is a
conformal rescaling. The action density with the aether-projected scalar
kinetic term, and the scalar and Einstein field equations, are stated.

**Needs.** The full TeVeS action (metric, scalar, unit vector), the scalar and
vector field equations, the lensing prediction, and the cosmological
perturbation spectrum. The known constraints (GW speed, cluster lensing, CMB)
should then be checked rather than asserted.

**Verdict.** V1 stated: the geometric core and the action now exist; the
derivation and the PPN limit do not.

**PPN and degrees of freedom.** See §4.16–4.17.

### 4.4 Brans–Dicke

**Now.** The field equation, the Cassini bound on $\omega$, the
$\omega\to\infty$ limit and the ghost pole.

**Needs.** The PPN map at finite $\omega$, the cosmological solution, and the
stability statement beyond the pole.

**Verdict.** Partial: field equations present.

### 4.5 f(R) gravity

**Now.** The algebraic field equation, the trace identity, the Starobinsky
potential, the scalar mass and the Einstein-frame plateau.

**Needs.** Well-posedness of the fourth-order system, the chameleon/screening
limit, and the perturbation equations used by cosmology.

**Verdict.** Partial.

### 4.6 Chameleon screening

**Now.** The density–mass–range chain, Yukawa suppression, the thin-shell
factor, and the exterior profile with screened and unscreened fifth-force
bounds.

**Needs.** Embedding in a specific scalar–tensor action and the cosmological
evolution of the screening radius.

**Verdict.** Mechanism, not a theory on its own.

### 4.7 Einstein–Aether

**Now.** The aether field and its field equations.

**Needs.** The PPN parameters, the linearised spectrum and the cosmological
background, plus the GW-speed constraint.

**Verdict.** Partial.

### 4.8 Massive gravity

**Now.** Fierz–Pauli, the vDVZ discontinuity and the dRGT mass term.

**Needs.** The nonlinear field equations, the absence of the Boulware–Deser
ghost, and the cosmological background.

**Verdict.** Partial.

### 4.9 Kaluza–Klein

**Now.** The five-dimensional metric, the Kaluza miracle and the gauge
transformation.

**Needs.** The full reduction of the five-dimensional Einstein equations,
including the scalar and the tower, and the PPN limit.

**Verdict.** Partial.

### 4.10 Lovelock gravity

**Now.** The Lovelock invariants and the generalised Kronecker symbol.

**Needs.** The field equations in $D\ge5$, their linearisation and the
cosmological solutions.

**Verdict.** Algebraic.

### 4.11 Einstein–Cartan

**Now.** Torsion and the Einstein–Cartan field equations.

**Needs.** The spin-fluid coupling, the avoidance-of-singularity claim and the
perturbation theory.

**Verdict.** Partial.

### 4.12 Teleparallel gravity

**Now.** The tetrad formulation, $f(T)$ gravity and the FLRW torsion ansatz.

**Needs.** The full $f(T)$ field equations, the extra degrees of freedom and
the PPN limit.

**Verdict.** Partial.

### 4.13 Nordström's theory

**Now.** The conformal metric, $S=-6\Box\phi/\phi^3$ and the Einstein–Fokker
equivalence.

**Needs.** Little: it is a complete, if empirically excluded, scalar theory.
The promotion here is to state its PPN parameters and its failure against
observation.

**Verdict.** Full as a toy theory; excluded observationally.

### 4.14 Galileon and Ostrogradsky

**Now.** The one-dimensional total-derivative and shift structure, the
degenerate velocity Hessian and the unbounded Hamiltonian, contrasted with a
positive-definite kinetic term.

**Needs.** The covariant Galileon action, its field equations and the
Vainshtein screening solution.

**Verdict.** Mechanism plus a no-go check.

### 4.15 PPN parameters

**Now.** The parameter dictionary.

**Needs.** Nothing for promotion: PPN is the comparison framework V2, not a
theory. Its role is to receive the parameters from the sections above.

**Verdict.** Framework.

### 4.16 PPN parameters of the three candidates

The parameterised post-Newtonian expansion compares a metric theory with the
Solar-System data through $\gamma$, $\beta$, the preferred-frame parameters
$\alpha_1,\alpha_2$, and the Whitehead and conservation parameters $\xi$,
$\zeta_i$, $\alpha_3$. The values below are collected from the literature; none
is re-derived here, and none is machine-checked.

| Theory | $\gamma$ | $\beta$ | $\alpha_1$ | $\alpha_2$ | $\alpha_3,\xi,\zeta_i$ | Status |
| --- | --- | --- | --- | --- | --- | --- |
| MOND (non-relativistic) | — | — | — | — | — | not a metric theory; PPN requires a relativistic completion |
| MOG / STVG | $1$ in the Moffat–Toth treatment, $1/3$ in the Deng–Xie–Huang treatment | theory-dependent | generically nonzero | generically nonzero | not all determined | contested; the vector couples to matter, so the Einstein equivalence principle fails and the standard PPN map is conditional |
| TeVeS | $1$ | $1$ | generically nonzero, $\lvert\alpha_1\rvert\lesssim10^{-4}$ | generically nonzero, $\lvert\alpha_2\rvert\lesssim4\times10^{-7}$ | $\alpha_3=\xi=\zeta_i=0$ | passes $\gamma$ and $\beta$; the preferred-frame parameters constrain the vector sector |

For TeVeS, Bekenstein's original calculation gives $\gamma=1$ for the physical
metric, and $\beta=1$ after the erratum; Tamaki's general treatment confirms
$\gamma=1$, $\beta=1$ under the assumption that both metrics are Minkowski at
zeroth order, and finds $\alpha_3=\xi=\zeta_i=0$. The preferred-frame
parameters were computed by Sagi: they are generically nonzero even when the
vector coupling is switched off, because matter couples to the disformal
metric rather than to the Einstein metric.

With the simple Maxwell-type vector action, Sagi's expressions are

$$\alpha_1=\frac{4G}{K}\left((2K-1)e^{-4\phi_0}-e^{4\phi_0}+8\right)-8,
\qquad
\alpha_2=\frac{2G}{(2-K)^2}\left(3(2-K)-(K+4)e^{4\phi_0}\right)-1,$$

where $K$ is the vector coupling, $k$ the scalar coupling, $\phi_0$ the
cosmological value of the scalar, and
$G=\left(\frac{1}{1-K/2}+\frac{k}{4\pi}\right)^{-1}$ in units $G_N=1$. The
divergence of the vector equation links the two by
$\phi_0=-\tfrac14\ln\frac{2}{2-K}$, so that $e^{4\phi_0}=(2-K)/2$ and the
expressions reduce to

$$\alpha_2=G-1,\qquad
\alpha_1=\frac{2G(24-4K-K^2)}{K(2-K)}-8 .$$

For the Einstein-Æther-type vector action the same calculation leaves
$\alpha_1$ and $\alpha_2$ tunable, and Sagi shows that they can be made small
within a modest range of coupling parameters. For the simple action they are
fixed once $K$ and $k$ are chosen.

Solar-System bounds
($\lvert\alpha_1\rvert\lesssim10^{-4}$,
$\lvert\alpha_2\rvert\lesssim4\times10^{-7}$) therefore constrain the vector
sector rather than being automatic.

For MOG the situation is unsettled. The Moffat–Toth treatment reports
$\gamma=1$; Deng, Xie and Huang report $\gamma=1/3$ in a scheme where the
vector field is kept but the PPN potentials are not extended, and the dispute
has not been resolved in the literature. Because the vector couples
universally to matter, STVG violates the Einstein equivalence principle, and
the standard PPN formalism - which assumes it - does not apply without
qualification.

MOND itself has no PPN parameters. AQUAL is a non-relativistic potential
theory; any $\gamma$ or $\beta$ attributed to MOND belongs to a relativistic
completion such as TeVeS or a newer construction, not to the AQUAL action.

**Formalised here.** The PPN language itself is machine-checked in
`Gravitation.PPNParameters`: the ten parameters (`PPNParameters`), the
general-relativistic point (`grParameters`), the leading metric components
`ppnG00`/`ppnGij` with their GR reductions, the Newtonian-limit slopes
`hasDerivAt_ppnG00` ($d g_{00}/dU=2$) and `hasDerivAt_ppnGij`
($d g_{ij}/dU=2\gamma\delta_{ij}$) at $U=0$, and the Solar-System observables
`lightDeflectionFactor`, `perihelionPrecessionFactor` and `nordtvedtParameter`
with their GR values $1$, $1$, $0$. The Brans–Dicke parameter
`bransDickeGamma` and its Cassini bound are stated, and the TeVeS values
`tevesParameters` ($\gamma=\beta=1$, $\xi=\zeta_i=0$, preferred-frame
$\alpha_1,\alpha_2$ as data) give `lightDeflectionFactor_teves` $=1$,
`perihelionPrecessionFactor_teves` $=1$ and `nordtvedtParameter_teves`
$=-\alpha_1+\tfrac23\alpha_2$. The MOG values `mogParameters` keep $\gamma$ as
data ($\beta=1$, preferred-frame and conservation parameters zero), with
`lightDeflectionFactor_mog` $=(1+\gamma)/2$ giving $1$ for the Moffat–Toth
treatment and $2/3$ for Deng–Xie–Huang. What remains open is the derivation of each
theory's parameters and the comparison with the Solar-System bounds; the
framework in which that comparison is to be made is now fixed.

### 4.17 Degrees of freedom and ghosts

| Theory | Tensor | Vector | Scalar | Total | Status |
| --- | --- | --- | --- | --- | --- |
| General relativity | 2 | — | — | 2 | — |
| STVG | 2 | 3 (massive Proca) | 1 for $G$, plus 1 if the vector mass $\mu$ is dynamical | 6 (7) | Proca sector ghost-free; the scalar needs a positive kinetic term and a bounded potential; no nonlinear Hamiltonian analysis is available |
| TeVeS | 2 | 3 (constrained unit timelike) | 1 | 6 | claimed ghost-free in the Hamiltonian analysis of Skordis–Złośnik; other analyses report a linear instability of the Schwarzschild–TeVeS solution, caustic formation in the vector field, and superluminal scalar modes for some parameter choices |

The counts are field-content counts, and the formalised Dirac formula
reproduces them once the constraint classification is supplied: a constrained
vector contributes three degrees of freedom, a massive vector also three, and
the metric two. The TeVeS vector is normalised with
respect to the Einstein metric, so its timelike component is not independent;
the scalar is unconstrained.

In this development the counting is formalised with Dirac's formula: the Proca
vector has four components and two second-class constraints (three degrees of
freedom), the unit vector four components and one first-class constraint
(three), the scalar one and the metric two, giving six for STVG and six for
TeVeS. For the Proca pair the brackets are computed in a finite-dimensional model:
with $\pi^0$ and $\sum_i\pi^i+m^2A_0$ the Dirac matrix is
$\begin{pmatrix}0&-m^2\\ m^2&0\end{pmatrix}$, whose determinant $m^4$ is
nonzero, so the two constraints are second-class. Smeared constraints are also
treated on a finite lattice: the bracket of $\pi^0(\xi)$ with the Gauss
constraint $G(\eta)$ is $-m^2\sum_i\xi_i\eta_i$, which has no nonzero null
direction, so the pair remains second-class after smearing. The continuum
bracket, with distributions and spatial derivatives, is not formalised. The
unit-vector sector has the complementary structure: its smeared primary
constraints are abelian, hence first-class, and the unit-norm condition is the
gauge slice, consistent with the $4-1=3$ count.

For STVG, the vector is a Proca field: its kinetic term is the Maxwell term
with a mass, which has no ghost at the quadratic level, and the scalar sector
is ghost-free provided its kinetic term has the standard sign and its potential
is bounded below. The known problem is not a ghost but the violation of the
equivalence principle and the resulting preferred-frame effects. No full
nonlinear Hamiltonian analysis of STVG is available to cite either way.

For TeVeS the literature is divided. The Hamiltonian analysis of Skordis and
Złośnik finds no ghosts, and the vector and scalar together add two dynamical
degrees of freedom to the two tensor modes. Seifert finds that the
Schwarzschild–TeVeS solution is linearly unstable for parameters in the
phenomenologically allowed range; Contaldi, Wiseman and Withers show that the
Maxwell-type vector action develops caustics; and Sagi finds that the
cosmological value of the scalar forces it negative, making scalar waves
superluminal. These are not all ghosts, but they are dynamical pathologies, and
they are why TeVeS is listed as partial rather than promoted.

## 5. Verdict

The promotion test (V1–V5 of §2) is applied to each alternative. The table
records, per theory, whether the action and field equations are formalised
(V1), whether a post-Newtonian limit is formalised (V2), whether a
degree-of-freedom or stability statement is formalised (V3), and the resulting
verdict. "Demoted" means the theory is recorded as a structural or
phenomenological statement, not as a full field theory in this development.

| Theory | V1 action/field eq | V2 PPN | V3 DOF/stability | Verdict |
| --- | --- | --- | --- | --- |
| MOND (AQUAL) | action density, residual and the 1D and whole-line action-to-field-equation route proved (`AqualVariation`) | weak-field limits `mu(x)/x -> 1` and `mu <= x`; PPN framework stated | — | demoted: structural, with the most complete action route (1D models) |
| MOG / STVG | action density, Proca equation and modified Einstein equation stated (`MogFieldTheory`) | literature values collected | Dirac count; smeared Proca and unit-vector brackets | demoted: structural |
| TeVeS | action density, scalar equation and modified Einstein equation stated (`TeVeSFieldTheory`) | literature values collected | Dirac count | demoted: structural |
| Brans–Dicke, f(R), chameleon, Einstein–Aether, massive gravity, Kaluza–Klein, Lovelock, Einstein–Cartan, teleparallel, Nordström, Galileon | stated in the first account | — | — | demoted: not promoted here |

No alternative is promoted to a full field theory in this development. The
formalised core on which a promotion would build is the AQUAL action route
(one-dimensional and whole-line), the PPN language (`PPNParameters`), the Dirac
degree-of-freedom count with the smeared Proca and unit-vector brackets
(`DiracCounting`), and the FLRW linear-perturbation layer (`Perturbation`),
whose Bardeen-form field equations and master equation are proved, together
with its dust reduction. The
per-theory derivations (STVG and TeVeS from their actions, the PPN parameters
of each theory, the continuum brackets) remain open.

## 6. The order of work

1. Derive the STVG and TeVeS field equations from their actions, adding the
   vector and scalar stress to the Einstein equation.
2. Compute V2 for every theory that passes V1, using the PPN dictionary.
3. Audit V3, starting with the theories whose actions carry higher derivatives
   or vector sectors. The literature audit of §4.17 is the starting point; a
   Dirac or Hamiltonian analysis is new work.
4. Add V4 for the theories that survive V2 and V3.
5. Apply V5 as a filter and record the verdicts in Section 4 of this account, demoting prose that no longer matches.

## 7. What is not claimed

- No alternative is a full field theory in this development today.
- The Euler-Lagrange residual of the AQUAL action is assembled, its two partial
  derivatives are computed, and stationarity is proved to be the MOND equation
  in a one-dimensional model. A finite-graph version computes the first
  variation, proves summation by parts, shows that stationarity under
  boundary-vanishing variations is the discrete Euler-Lagrange equation, and
  reproduces the Poisson solution with the exact quadratic profile on a
  three-site path. On an interval, integration by parts converts the
  first-variation integral to the residual integral; in the Poisson limit the
  action is differentiated under the integral, the fundamental lemma for
  continuous residuals is proved, and the quadratic profile on a general path
  converges to the continuum solution. The nonlinear interval variation derives
  its parametric `C^1` regularity from smoothness of the free function, its
  derivative, and the fields; the free-function corollary with nonvanishing field
  derivative is complemented by a global-derivative version. The sampled residual
  bridge is unconditional at both fixed and varying sites, the latter by Taylor's
  theorem at each moving centre. The whole-line action is differentiated without
  compact support, assuming the standard domination data for the parameter
  derivative. The STVG and TeVeS equations are stated, not derived from their
  actions.
- The PPN values of §4.16 are collected from the literature. The
  degree-of-freedom counts of §4.17 are reproduced by the formalised Dirac
  formula for the stated field content; the Proca and unit-vector brackets are
  computed on finite models, with the constraint classification as input data.
  No preferred-frame or ghost computation is carried out, and a continuum
  field-theoretic bracket is not formalised.
- No observational data analysis: PPN bounds and GW170817 are cited as filters,
  not re-derived.
- No claim that a theory failing V1 is physically wrong; only that it is not
  formalised as a field theory here.
- No quantum-gravity embedding. The structural correspondences in
  `QUANTUM-GRAVITY-MAPPING.md` are classification, not derivation.

## 8. Relation to the other accounts

The four accounts divide the subject by question, not by topic. The first asks
whether a given line element solves its field equations, and answers it for the
standard spacetimes. The second asks what initial data must satisfy and which
developments exist, and answers it for the linear model and for the isotropic,
anisotropic and time-symmetric families. The third states the
Choquet–Bruhat–Geroch theorem and records, layer by layer, how far the
development reaches towards it. This account asks a different question again:
not whether a theory is true, but what would have to be proved for it to be
counted as formalised, and how much of that is already done.

The boundary with the first account is the record of results: Section 3 is that
record, so the two accounts do not compete. The boundary with the PPN layer is
`PPNParameters`, which both use. Nothing here bears on the existence theory of
the second and third accounts; a modified theory would need its own Cauchy
problem, and none is attempted.

## 9. Reproducibility and trust

The development's build, axiom and proof-status checks apply unchanged. Any
promoted statement is fully proved like the rest, with no axiom of its own.

## References

1. M. Milgrom. *A modification of the Newtonian dynamics as a possible alternative to the hidden mass hypothesis.* ApJ 270 (1983) 365.
2. J. Bekenstein, M. Milgrom. *Does the missing mass problem signal the breakdown of Newtonian gravity?* ApJ 286 (1984) 7.
3. J. Bekenstein. *Relativistic gravitation theory for the modified Newtonian dynamics paradigm.* Phys. Rev. D 70 (2004) 083509.
4. J. W. Moffat. *Scalar–tensor–vector gravity theory.* JCAP 03 (2006) 004.
5. T. Clifton, P. G. Ferreira, A. Padilla, C. Skordis. *Modified gravity and cosmology.* Phys. Rept. 513 (2012) 1.
6. C. M. Will. *The confrontation between general relativity and experiment.* Living Rev. Relativ. 17 (2014) 4.
7. B. P. Abbott et al. *Gravitational waves and gamma-rays from a binary neutron star merger: GW170817 and GRB 170817A.* ApJL 848 (2017) L13.
8. C. Skordis, T. Złośnik. *New relativistic theory for modified Newtonian dynamics.* Phys. Rev. Lett. 127 (2021) 161302.
9. T. Tamaki. *Post-Newtonian parameters in the tensor-vector-scalar theory.* Phys. Rev. D 77 (2008) 124020. arXiv:0803.4309.
10. E. Sagi. *Preferred frame parameters in the tensor-vector-scalar theory of gravity and its generalization.* Phys. Rev. D 80 (2009) 044032. arXiv:0905.4001.
11. J. W. Moffat, V. T. Toth. *The modified gravity (MOG) theory and its cosmology.* arXiv:0905.2226 (reply to the Deng–Xie–Huang comment).
12. X. Deng, Y. Xie, C.-G. Huang. *Comment on 'Modified scalar-tensor-vector gravity theory and the constraint on its parameters'.* arXiv:0905.0225.
13. C. Skordis, T. Złośnik. *Can TeVeS be a viable theory of gravity?* arXiv:1402.4696.
14. M. D. Seifert. *Stability of spherically symmetric spacetimes in metric $f(R)$ gravity and TeVeS.* Phys. Rev. D 76 (2007) 064002. arXiv:gr-qc/0703060.
15. C. R. Contaldi, T. Wiseman, B. Withers. *TeVeS gets caught on caustics.* Phys. Rev. D 78 (2008) 044034. arXiv:0802.1215.
16. A. Vergara Gil. *The Einstein Field Equations, Formalised.* First account of the series, 2026.
17. A. Vergara Gil. *The Initial-Value Problem for the Einstein Equations.* Second account of the series, 2026.
18. A. Vergara Gil. *The Choquet–Bruhat–Geroch Theorem.* Third account of the series, 2026.
