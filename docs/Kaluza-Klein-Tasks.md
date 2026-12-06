# The Kaluza–Klein Programme

*Tasks K1–K7: testing whether four-dimensional Yang–Mills can be obtained from
higher-dimensional general relativity*

> **Scope.** These tasks formalise the *classical* Kaluza–Klein reduction and
> the *linearised* mass spectrum.  They do not construct a quantum Yang–Mills
> theory, and none of them is claimed to solve the Millennium problem.  The
> purpose is to make the hypothesis precise and to find the first point at
> which it fails.

## 1. Why this order

The programme has one stop/go question:

> Does an unwarped compactification produce a positive mass for the
> four-dimensional gauge field?

The answer is expected to be **no**: the gauge field is a zero mode of the
higher-dimensional Einstein operator.  K5 is therefore placed early.  If K5
closes with the expected no-go, the programme must add a warp factor, a
boundary, or a confining IR geometry before it can address the mass gap.  K6 is
the first warped model; K2–K4 supply the reduction that makes the statement
Yang–Mills rather than an arbitrary gauge theory.

The dependency graph is

```text
K1 ──> K2 ──> K3 ──> K4
 │              └──> K7
 └──> K5 ──> K6
```

K1 and K5 can start together.  K4 and K6 are independent of each other.

## 2. Conventions

Let the higher-dimensional spacetime have dimension \(D=4+d\), with
coordinates \(x^\mu\) \((\mu=0,1,2,3)\) and internal coordinates \(y^a\)
\((a=1,\dots,d)\).  The metric ansatz is

\[
  ds_D^2
  = g_{\mu\nu}(x)\,dx^\mu dx^\nu
  + \phi(x,y)^2\,k_{ab}(y)
    \bigl(dy^a + A^a{}_\mu(x,y)\,dx^\mu\bigr)
    \bigl(dy^b + A^b{}_\nu(x,y)\,dx^\nu\bigr),
\]

with \(k_{ab}\) a fixed internal metric, \(\phi\) the dilaton/radion, and
\(A^a{}_\mu\) the gauge field.  For the nonabelian case, \(k_{ab}\) is replaced
by the Killing metric on a compact group \(K\), and \(A_\mu\) takes values in
its Lie algebra; the internal part is then a left-invariant metric on \(K\).

The sign convention is the one already used by the repository:
\((+,-,-,-)\) in four dimensions, with the Riemann tensor contracted as
\(R_{\mu\nu}=R^\rho{}_{\mu\rho\nu}\).

## 3. Task ledger

| Id | Task | Closing statement | Depends on | Size |
| --- | --- | --- | --- | --- |
| K1 | KK metric, inverse, gauge shift | The block metric kkMetric g A φ has the stated inverse and determinant, and the coordinate shift \(y^a\mapsto y^a+\lambda^a(x)\) sends \(A^a{}_\mu\mapsto A^a{}_\mu+\partial_\mu\lambda^a\) | — | small |
| K2 | Abelian KK reduction | For \(d=1\), the five-dimensional vacuum Einstein equations for kkMetric are equivalent to the four-dimensional Einstein–Maxwell equations together with the scalar equation | K1 | large |
| K3 | Nonabelian KK reduction | For a compact group \(K\), the \(D\)-dimensional scalar curvature of the bundle metric decomposes as \(R_D=R_4-\tfrac14 F^a_{\mu\nu}F^{a\mu\nu}+\text{(radion terms)}\), with the exact coefficient fixed by the internal normalisation | K1 | large |
| K4 | Six-dimensional \(S^2\) reduction | Pure six-dimensional Einstein gravity on \(M^4\times S^2\) reduces to four-dimensional Einstein–Yang–Mills with gauge kinetic matrix of rank two | K3 | large |
| K5 | Unwarped gauge zero mode | On a product background \(M^4\times K\), the four-dimensional gauge field is a zero eigenmode of the linearised Einstein operator; unwarped KK does not give the Yang–Mills sector a positive mass | K1 | medium |
| K6 | Warped gap criterion | For a specified warped background, the gauge KK modes reduce to a one-dimensional Schrödinger problem, and the spectrum has a positive bottom exactly when the associated quadratic form is coercive | K5 | medium |
| K7 | Coupling normalisation | The four-dimensional gauge coupling and Planck mass satisfy \(1/g_4^2=\operatorname{Vol}(K)/g_D^2\) and \(M_{\mathrm{Pl}}^2=M_D^{D-2}\operatorname{Vol}(K)\) for the normalisation of K1 | K3 | small |

“Size” is the expected formalisation effort, not importance.  K5 is the
highest-value task because it can terminate the naive programme.

## 4. Task statements

### K1 — KK metric, inverse, and gauge shift

**Deliverable.** A definition

```lean
kkMetric (g : Matrix (Fin 4) (Fin 4) ℝ)
    (A : Fin 4 → ℝ) (φ : ℝ) (k : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ
```

for the abelian ansatz, its block inverse, and the determinant identity.

**Closing statement.** The following are proved for the ansatz:

1. **kkMetric_inverse**: the inverse has the block form
   \[
     g_D^{-1}=
     \begin{pmatrix}
       g^{-1} & -g^{-1}A \\
       -A^T g^{-1} & k^{-1}/\phi^2 + A^T g^{-1}A
     \end{pmatrix};
   \]
2. **kkMetric_det**: \(\det g_D=\phi^{2d}\det g\,\det k\);
3. **kkMetric_gauge**: the coordinate change \(y^a\mapsto y^a+\lambda^a(x)\)
   transforms \(A^a{}_\mu\) by \(\partial_\mu\lambda^a\), and leaves the
   block form invariant.

**Why first.** Every later computation differentiates these blocks.  The gauge
shift is the precise sense in which the higher-dimensional metric contains a
four-dimensional gauge field.

**Minimum viable target.** Start with \(d=1\), \(\phi=1\), \(k=1\).  The
nonabelian version belongs to K3.

---

### K2 — Abelian KK reduction

**Deliverable.** A component-level theorem

```lean
kk_vacuum_iff_einsteinMaxwell :
  (∀ M N, ricciD (kkMetric g A φ k) M N = 0) ↔
    (einstein4 g = maxwellStress A ∧ scalarEquation g A φ)
```

for the five-dimensional ansatz, with the scalar equation written explicitly.

**Closing statement.** For \(d=1\), the five-dimensional vacuum Einstein
equations for kkMetric are equivalent to the four-dimensional
Einstein–Maxwell equations with stress-energy
\[
  T_{\mu\nu}=F_{\mu\rho}F_\nu{}^\rho-\tfrac14 g_{\mu\nu}F_{\rho\sigma}F^{\rho\sigma}
\]
together with the equation for \(\phi\).  The equivalence is componentwise:
the \(\mu\nu\), \(\mu5\), and \(55\) components give the four-dimensional
Einstein equation, the Maxwell equation, and the scalar equation respectively.

**Split before proving.** Do not attempt the equivalence as one lemma.  The
minimum sequence is:

1. **kkChristoffel_4d**, **kkChristoffel_mixed**, **kkChristoffel_internal**;
2. **kkRicci_4d**, **kkRicci_mixed**, **kkRicci_internal**;
3. **kkRicci_4d_eq_einsteinMaxwell**;
4. **kkRicci_mixed_eq_maxwell**;
5. **kkRicci_internal_eq_scalar**;
6. **kk_vacuum_iff_einsteinMaxwell**.

**Why.** This is the smallest complete derivation of a four-dimensional gauge
equation from a higher-dimensional vacuum equation.  It is also the check that
the ansatz has the right normalisation before the nonabelian case.

---

### K3 — Nonabelian KK reduction

**Deliverable.** A bundle metric for a compact group \(K\), a connection
\(A=A_\mu^a T_a dx^\mu\), and the scalar-curvature decomposition.

**Closing statement.** For the left-invariant metric on \(K\) with Killing
form \(k_{ab}\), the \(D\)-dimensional scalar curvature of the bundle metric is

\[
  R_D
  = R_4
    - \tfrac14 \phi^2 k_{ab}F^a_{\mu\nu}F^{b\mu\nu}
    + \text{(terms in }\partial\phi\text{ and }\phi\text{)} ,
\]

with the coefficient \(-\tfrac14\) fixed by the normalization
\(\operatorname{tr}(T_aT_b)=k_{ab}\).  Consequently the Einstein–Hilbert action
reduces to

\[
  S_D
  = \int d^4x\sqrt{-g}\,
    \phi^d\Bigl(R_4
      - \tfrac14 \phi^2 k_{ab}F^a_{\mu\nu}F^{b\mu\nu}
      + \dots\Bigr).
\]

**Split before proving.**

1. Define the bundle metric and its inverse.
2. Compute the internal connection coefficients in the left-invariant frame.
3. Prove the curvature decomposition as an algebraic identity in
   \(F^a_{\mu\nu}\) and \(\partial\phi\).
4. Check the coefficient numerically on a two-parameter family of
   \(SU(2)\) connections before formalising.
5. Prove the action identity from the scalar-curvature identity and the
   volume form.

**Why.** This is the actual “Yang–Mills from KK” theorem.  K2 is the abelian
shadow; K3 is the nonabelian content.

**Risk.** The coefficient and the radion normalization are easy to get wrong.
The numerical check is mandatory before the Lean statement is published.

---

### K4 — Six-dimensional \(S^2\) reduction

**Deliverable.** A six-dimensional metric on \(M^4\times S^2\) and the
reduction of pure Einstein gravity to four-dimensional Einstein–Yang–Mills.

**Closing statement.** For the explicit \(S^2\) ansatz with two Killing
vectors, the six-dimensional Einstein–Hilbert action reduces to

\[
  S_6
  = \int d^4x\sqrt{-g}\,
    \Bigl(R_4 - \tfrac14 K_{ij}F^i_{\mu\nu}F^{j\mu\nu}
      + \text{(moduli terms)}\Bigr),
\]

where the gauge kinetic matrix \(K_{ij}\) has rank two, and the two gauge
fields are the two Killing directions.  The reduction reproduces the
Einstein–Yang–Mills action with the normalization of K3.

**Depends on.** K3.

**Why.** This is the concrete pure-gravity reduction that makes the
KK programme testable: no independent Yang–Mills field is inserted by hand.
The rank-two kinetic matrix is a check that the internal isometry group is
being represented correctly.

**Minimum viable target.** The abelian \(U(1)^2\) reduction on \(S^2\) first;
the nonabelian completion is a separate target.

---

### K5 — Unwarped gauge zero mode

**Deliverable.** A linearised spectrum statement for a product background
\(M^4\times K\).

**Closing statement.** Let \(\bar g\) be a product metric
\(g_4\oplus k_K\) on \(M^4\times K\).  Linearise the Einstein operator around
\(\bar g\).  The metric fluctuation

\[
  h_{\mu a}=\partial_\mu\lambda_a(y)
\]

is a pure gauge mode, and the four-dimensional gauge field
\(A_\mu^a(x)\) is a zero eigenmode:

\[
  \mathcal L_{\bar g} h^{(A)}=0,
  \qquad m_A^2=0.
\]

Therefore an unwarped compactification does not give the Yang–Mills sector a
positive mass.  The KK tower may have a gap \(1/R\), but that gap is in the
gravitational/scalar tower, not in the four-dimensional gauge field.

**Depends on.** K1.

**Why this is the stop/go gate.** If this closes as stated, the hypothesis
“Yang–Mills comes from GR with small modifications” requires a modification
that removes the gauge zero mode: warping, a boundary, or a confining
background.  If it cannot be stated cleanly, the programme is not yet precise
enough to test.

**Minimum viable target.** The abelian case on \(M^4\times S^1\).  The
nonabelian case is the same Hodge/de Rham statement fibrewise.

---

### K6 — Warped gap criterion

**Deliverable.** A warped background

\[
  ds^2=e^{2A(y)}\eta_{\mu\nu}dx^\mu dx^\nu
      + g_{ab}(y)dy^a dy^b
\]

and the gauge-mode equation obtained from K5.

**Closing statement.** After separating the four-dimensional gauge field, the
transverse mode \(\psi(y)\) satisfies a Sturm–Liouville equation

\[
  -\frac{1}{\sqrt{g}}\partial_a
    \bigl(\sqrt{g}\,g^{ab}\partial_b\psi\bigr)
  + V_A(y)\psi
  = m^2 e^{-2A}\psi .
\]

For a specified warp factor (first target: a hard-wall interval), the spectrum
\(\{m_n^2\}\) has a positive bottom \(m_1^2>0\) exactly when the associated
quadratic form is coercive on the admissible modes.

**Depends on.** K5.

**Why.** This is the first place where a mass gap can actually appear.  It is
model-dependent: the theorem is about a specified warped background, not about
all KK reductions.

**Non-goal.** Do not state “warped KK has a mass gap” without the warp factor
and the boundary conditions.  The task is the criterion, then one worked
example.

---

### K7 — Coupling normalisation

**Deliverable.** The dimensional-reduction identities for the gauge coupling
and Planck mass.

**Closing statement.** With the normalisation of K1,

\[
  \frac{1}{g_4^2}=\frac{\operatorname{Vol}(K)}{g_D^2},
  \qquad
  M_{\mathrm{Pl}}^2=M_D^{D-2}\operatorname{Vol}(K).
\]

**Depends on.** K3.

**Why.** Without these identities the reduction is only a formal action; with
them it makes contact with the observed coupling and with the lattice
normalisation.  This is also the place to record the hierarchy problem: a
large volume lowers \(M_D\), and the same volume suppresses \(g_4\).

**Minimum viable target.** The algebraic identities for a product internal
space, before any warping.

## 5. Subtask ledger

Each K task is too large to prove in one block.  The subtasks below are the
smallest units that can be stated, compiled and published independently.  A
subtask that is a definition has no separate prove2me target; a subtask that is
a theorem is one target.

### K1 — metric algebra

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| K1.1 | Index split | A bijection between `Fin 4 ⊕ Fin d` and `Fin (4 + d)`, with block projections **4dPart**, **internalPart** and their inverse laws | — |
| K1.2 | Block metric | The definition **kkMetric** is symmetric and agrees with the four-dimensional metric on the `4d` block and with `φ²k` on the internal block | K1.1 |
| K1.3 | Inverse | The block inverse formula holds entrywise on all four blocks | K1.2 |
| K1.4 | Determinant | `det kkMetric = φ^(2d) * det g * det k` | K1.2 |
| K1.5 | Abelian gauge shift | For `d = 1`, the coordinate change `y ↦ y + λ(x)` leaves the metric in block form and sends `A_μ ↦ A_μ + ∂_μλ` | K1.2 |
| K1.6 | General gauge shift | For arbitrary `d`, `y^a ↦ y^a + λ^a(x)` sends `A^a_μ ↦ A^a_μ + ∂_μλ^a` and preserves the block form | K1.5 |

K1.1–K1.4 are the minimum set needed by K2 and K5.  K1.3 is the first
nontrivial computation; do not combine it with K1.4.

### K2 — abelian reduction

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| K2.1 | Spatial Christoffel | The `Γ^μ_{νρ}` components of the five-dimensional metric, in terms of `Γ^μ_{νρ}(g)`, `A`, `φ` and their derivatives | K1.3 |
| K2.2 | Mixed Christoffel | The `Γ^μ_{ν5}` components | K2.1 |
| K2.3 | Gauge Christoffel | The `Γ^5_{νρ}` components, including the field strength `F_{νρ}` | K2.1 |
| K2.4 | Internal Christoffel | The `Γ^5_{ν5}` and `Γ^5_{55}` components | K2.1 |
| K2.5 | Four-dimensional Ricci | The `R_{μν}` component identity, with the Maxwell stress and the `φ` terms separated | K2.1–K2.4 |
| K2.6 | Mixed Ricci | The `R_{μ5}` component is the Maxwell equation up to the scalar cross-term | K2.5 |
| K2.7 | Internal Ricci | The `R_{55}` component is the scalar equation | K2.5 |
| K2.8 | Assembly | The five-dimensional vacuum equations are equivalent to the four-dimensional Einstein–Maxwell system plus the scalar equation | K2.5–K2.7 |

K2.5–K2.7 can be proved in parallel once the Christoffel table is complete.  The
assembly K2.8 is only logic over those three identities.

### K3 — nonabelian reduction

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| K3.0 | Normalisation check | A numerical or symbolic check of the coefficient of `F^a_{μν}F^{aμν}` on a two-parameter `SU(2)` family; recorded before the Lean statement is fixed | K1.6 |
| K3.1 | Internal frame | The left-invariant frame on the compact group, its structure constants, and the Killing metric **k_ab** | K1.6 |
| K3.2 | Connection and curvature | The bundle connection `A = A^a_μ T_a dx^μ` and the components of its curvature, including the commutator term | K3.1 |
| K3.3 | Internal Christoffel | The internal connection coefficients in the left-invariant frame | K3.1, K3.2 |
| K3.4 | Internal Ricci | The internal Ricci tensor of the bundle metric | K3.3 |
| K3.5 | Scalar decomposition | The identity `R_D = R_4 - (1/4) k_ab F^a_{μν}F^{bμν} + radion terms`, with the coefficient fixed by K3.0 | K3.4 |
| K3.6 | Action reduction | The Einstein–Hilbert action reduces to the four-dimensional action with the Yang–Mills term | K3.5 |
| K3.7 | Normalisation | The coefficient in K3.5 is independent of the chosen basis of the Lie algebra and agrees with the trace normalisation | K3.5 |

K3.0 is a gate, not an optional check.  If the coefficient does not match the
source convention, stop and correct the normalisation before any Lean target is
published.

### K4 — six-dimensional reduction

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| K4.1 | Internal sphere | The round metric on `S²`, its Killing vectors and its scalar curvature | K3.1 |
| K4.2 | Six-dimensional ansatz | The metric on `M⁴ × S²` built from K4.1 and two gauge fields | K4.1 |
| K4.3 | Internal curvature | The internal Ricci and scalar curvature of the ansatz | K4.2 |
| K4.4 | Action reduction | The six-dimensional Einstein–Hilbert action reduces to a four-dimensional Einstein–Yang–Mills action | K4.3 |
| K4.5 | Gauge kinetic matrix | The kinetic matrix **K_ij** has rank two and its two gauge fields are the two Killing directions | K4.4 |
| K4.6 | Normalisation match | The reduced action agrees with K3.6 after identifying the internal frame | K4.5, K3.6 |

K4.1 and K4.3 are geometry; K4.4–K4.6 are the reduction proper.  The rank-two
statement K4.5 is the check that no extra gauge field has been inserted by hand.

### K5 — unwarped zero mode

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| K5.1 | Product background | The product metric `g₄ ⊕ k_K` and its Levi-Civita connection | K1.3 |
| K5.2 | Linearised operator | The linearised Einstein operator on symmetric perturbations of the product background | K5.1 |
| K5.3 | Gauge fluctuation | The perturbation `h_{μa} = ∂_μ λ_a(y)` is pure gauge | K5.2 |
| K5.4 | Abelian zero mode | On `M⁴ × S¹`, the four-dimensional gauge field is a zero eigenmode of the linearised operator | K5.3 |
| K5.5 | No positive gauge mass | The zero eigenvalue is in the gauge-sector spectrum; unwarped KK does not produce a positive gauge mass | K5.4 |
| K5.6 | Nonabelian extension | The same zero-mode statement fibrewise for a compact group `K` | K5.4, K3.1 |

K5.4 is the stop/go theorem.  K5.5 is the interpretation step and must state
exactly which operator's spectrum is being discussed; it is not a statement
about the full KK tower.

### K6 — warped gap

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| K6.1 | Warped metric | A warped metric `e^{2A(y)}η ⊕ g_K(y)` with the warp factor and internal metric as fields | K5.1 |
| K6.2 | Mode ansatz | The gauge-mode ansatz separating `A_μ(x)` and a transverse profile `ψ(y)` | K6.1 |
| K6.3 | Mode equation | The profile satisfies the stated Sturm–Liouville equation | K6.2 |
| K6.4 | Quadratic form | The associated quadratic form `Q(ψ)` and its domain of admissible profiles | K6.3 |
| K6.5 | Gap criterion | The spectrum has a positive bottom exactly when `Q` is coercive on the admissible domain | K6.4 |
| K6.6 | Hard-wall example | For the specified hard-wall interval, `Q` is coercive and the first eigenvalue is positive | K6.5 |
| K6.7 | Mass formula | The four-dimensional mass is the eigenvalue of the Sturm–Liouville problem, with the warp factor normalisation stated explicitly | K6.6 |

K6.5 is abstract and can be proved before K6.6.  K6.6 is the first model that
actually exhibits a gap; without it the criterion is only a reformulation.

### K7 — normalisation

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| K7.1 | Internal volume | The volume of the internal space for the metric **k_K** | K3.1 |
| K7.2 | Gauge coupling | The coefficient of the Yang–Mills term gives `1/g₄² = Vol(K)/g_D²` | K3.6, K7.1 |
| K7.3 | Planck mass | The Einstein–Hilbert term gives `M_Pl² = M_D^{D-2} Vol(K)` | K3.6, K7.1 |
| K7.4 | Hierarchy relation | Eliminating `Vol(K)` gives the stated relation between `g₄`, **M_Pl** and **M_D** | K7.2, K7.3 |

K7.2 and K7.3 are independent once K7.1 is available.  K7.4 is only algebra.

### First proof order

1. **K1.1–K1.5** and **K5.1–K5.4** in parallel.  These give the metric and the
   first stop/go statement.
2. **K2.1–K2.4**, then K2.5–K2.8.  This is the first complete reduction.
3. **K3.0–K3.5**, then K3.6–K3.7.  This is the nonabelian content.
4. **K5.5–K5.6**, then **K6.1–K6.6**.
5. **K4.1–K4.6** and **K7.1–K7.4** once K3 is stable.

No subtask may be closed by a numerical check alone.  The numerical checks
(K3.0 and the coefficient checks inside K4) gate a formal statement; they do not
replace its proof.

## 6. Acceptance and publication rules

Every task follows the repository rules:

1. Prove in the library first, split into meaningful lemmas.
2. Package one standalone `Solutions/Sol_KK_*.lean` per theorem, ending in
   root `theorem solution`, with no `sorry`.
3. Compile against the exact platform preamble before publishing.
4. Run the full library gate: silent `lake build`, `check_messages.sh`,
   `audit_axioms.sh`, `check_census.sh`, `proof_status.sh --check`.
5. Commit one task at a time, containing only that task's files.
6. Record the platform id and submission id in `Solutions/README.md` and
   `docs/Task-List.md`.

A task closes only when its closing statement is proved from its hypotheses.
A numerical check, a formal computation, or a conditional reduction is partial
work, not closure.

## 7. What would make the programme fail

The programme fails early if K5 proves the gauge zero mode is unavoidable in
the unwarped case and K6 cannot produce a positive bottom for any admissible
warp factor without breaking four-dimensional gauge invariance.  That would not
disprove Yang–Mills; it would show that this particular geometric origin does
not supply the mass gap.

The programme also fails to address the Millennium problem if it stops at K7:
a classical reduction plus a linearised spectrum is not a quantum theory.  K5
and K6 are the honest tests of the hypothesis; K1–K4 and K7 are the scaffolding
that makes those tests meaningful.
