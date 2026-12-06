# The Einstein–Cartan Programme

*Tasks EC1–EC5: can torsion supply a Yang–Mills sector?*

> **Scope.** Einstein–Cartan theory is general relativity with an independent
> metric-compatible connection.  Its extra field is torsion, not an internal
> gauge field.  These tasks test whether torsion can produce a Yang–Mills-like
> sector, and where the identification fails.  None of them constructs a
> quantum Yang–Mills theory.

## 1. Why this order

The programme has one structural question:

> Is the Einstein–Cartan connection a connection on an internal bundle, or only
> on the Lorentz frame bundle?

The expected answer is the second.  EC1–EC3 make the torsion algebra and the
torsion-squared action precise.  EC5 is the no-go gate: if the connection is
Lorentz rather than internal, then Einstein–Cartan does not derive QCD, however
useful it is as a modified theory of gravity.

Dependency graph:

```text
EC1 ──> EC2 ──> EC3
  │              └──> EC5
  └──> EC4 ──────────> EC5
```

EC1 and EC4 can start together.  EC5 is the stop/go task.

## 2. Conventions

The connection is \(\Gamma^\lambda{}_{\mu\nu}\), metric-compatible,
\(\nabla_\lambda g_{\mu\nu}=0\), but not symmetric.  Torsion is

\[
  T^\lambda{}_{\mu\nu}
  = \Gamma^\lambda{}_{\mu\nu}-\Gamma^\lambda{}_{\nu\mu}.
\]

The contortion is

\[
  K^\lambda{}_{\mu\nu}
  = \tfrac12
    \bigl(T^\lambda{}_{\mu\nu}
      + T_{\mu}{}^\lambda{}_\nu
      + T_{\nu}{}^\lambda{}_\mu\bigr),
\]

and the Levi-Civita connection is \(\mathring\Gamma\).  The Lorentz connection
is \(\omega^{ab}{}_\mu\), with curvature
\(R^{ab}{}_{\mu\nu}=\partial_\mu\omega^{ab}{}_\nu-\cdots\).

## 3. Task ledger

| Id | Task | Closing statement | Depends on | Size |
| --- | --- | --- | --- | --- |
| EC1 | Torsion decomposition | Every metric-compatible connection is \(\Gamma=\mathring\Gamma+K\), with \(K_{\lambda\mu\nu}=-K_{\lambda\nu\mu}\) | — | small |
| EC2 | Palatini variation | Varying the Einstein–Hilbert action with independent connection gives the torsion equation; torsion vanishes in vacuum | EC1 | medium |
| EC3 | Torsion-squared reduction | The curvature and action decompose into the Levi-Civita part plus contortion-squared terms, with no internal Yang–Mills kinetic term | EC2 | large |
| EC4 | Fermion coupling | Integrating out torsion in the Dirac action produces a spin–spin contact term, with no internal colour index | EC1 | medium |
| EC5 | Lorentz no-go | The Einstein–Cartan connection is a Lorentz connection; it cannot be identified with an internal simple gauge connection without additional fields | EC3, EC4 | medium |

## 4. Task statements

### EC1 — torsion decomposition

**Closing statement.** For a metric-compatible connection, the contortion
formula above holds and

\[
  \Gamma^\lambda{}_{\mu\nu}
  = \mathring\Gamma^\lambda{}_{\mu\nu}
  + K^\lambda{}_{\mu\nu}.
\]

**Why first.** Every later identity is a consequence of this split.

### EC2 — Palatini variation

**Closing statement.** The first variation of

\[
  S[g,\Gamma]=\int d^4x\sqrt{-g}\,g^{\mu\nu}R_{\mu\nu}(\Gamma)
\]

with respect to \(\Gamma\) vanishes exactly when

\[
  T^\lambda{}_{\mu\nu}=0
\]

in the absence of spin sources.  With a Dirac source, the torsion equation is
algebraic and \(T\sim\) the spin current.

**Why.** This is the precise sense in which Einstein–Cartan is a modification
of GR: torsion is non-propagating and is fixed by matter.

### EC3 — torsion-squared reduction

**Closing statement.** The curvature decomposition

\[
  R_{\mu\nu}(\Gamma)
  = R_{\mu\nu}(\mathring\Gamma)
    + \text{(contortion derivatives)}
    + \text{(contortion quadratic terms)}
\]

holds, and the resulting action contains \(K^2\) terms.  The quadratic terms
are not of the form
\(\operatorname{tr}(F_{\mu\nu}F^{\mu\nu})\) for an internal simple group.

**Why.** This is the strongest point in favour of the programme: torsion
squared looks like a gauge kinetic term.  The task is to prove exactly what it
is and what it is not.

### EC4 — fermion coupling

**Closing statement.** The Dirac action with the torsionful connection, after
using the algebraic torsion equation, is equivalent to the Levi-Civita Dirac
action plus a four-fermion contact term.  The contact term carries spinor and
Lorentz indices, not an internal colour index.

**Why.** This is the physical channel through which torsion could mimic a
gauge interaction.  The index structure decides whether it can be Yang–Mills.

### EC5 — Lorentz no-go

**Closing statement.** The Einstein–Cartan connection takes values in the
Lorentz Lie algebra \(\mathfrak{so}(3,1)\), not in the Lie algebra of a compact
simple internal group.  Any identification with a Yang–Mills connection
requires an additional bundle map that is not part of the theory; without such
a map, the two connections have different structure groups and cannot be
identified naturally.

**Why.** This is the stop/go gate.  If EC5 closes as expected, the
Einstein–Cartan route is a modified-gravity programme, not a derivation of
Yang–Mills.

## 5. Subtask ledger

### EC1 — torsion decomposition

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| EC1.1 | Torsion definition | The torsion tensor is antisymmetric in its lower indices | — |
| EC1.2 | Contortion formula | The contortion defined above has the stated antisymmetry | EC1.1 |
| EC1.3 | Connection split | Every metric-compatible connection is Levi-Civita plus contortion | EC1.2 |
| EC1.4 | Metric compatibility | The contortion part is metric-compatible, so the split preserves \(\nabla g=0\) | EC1.3 |

### EC2 — Palatini variation

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| EC2.1 | Action | The Palatini action is stated with independent metric and connection | EC1.3 |
| EC2.2 | First variation | The variation with respect to the connection is computed | EC2.1 |
| EC2.3 | Torsion equation | The variation vanishes iff the torsion equals the spin source | EC2.2 |
| EC2.4 | Vacuum case | With zero spin source, torsion vanishes | EC2.3 |

### EC3 — torsion-squared reduction

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| EC3.1 | Curvature split | The Riemann tensor splits into Levi-Civita plus contortion terms | EC1.3 |
| EC3.2 | Quadratic terms | The contortion-squared part is isolated | EC3.1 |
| EC3.3 | Action reduction | The action is rewritten as the Levi-Civita action plus \(K^2\) | EC3.2 |
| EC3.4 | No internal YM term | The \(K^2\) term is not an internal Yang–Mills kinetic term | EC3.3 |

### EC4 — fermion coupling

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| EC4.1 | Spinor covariant derivative | The torsionful Dirac operator is defined | EC1.3 |
| EC4.2 | Algebraic torsion | Torsion is eliminated using the spin current | EC4.1, EC2.3 |
| EC4.3 | Contact term | The reduced action has a spin–spin contact term and no colour index | EC4.2 |

### EC5 — Lorentz no-go

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| EC5.1 | Structure group | The Einstein–Cartan connection is a connection on the Lorentz frame bundle | EC1.3 |
| EC5.2 | Internal versus Lorentz | An internal simple gauge connection and a Lorentz connection have different structure groups and transformation laws | EC5.1 |
| EC5.3 | No-go | There is no natural identification of the two without an additional bundle map | EC5.2 |

## 6. First proof order

1. **EC1.1–EC1.4**.
2. **EC2.1–EC2.4** and **EC4.1–EC4.3** in parallel.
3. **EC3.1–EC3.4**.
4. **EC5.1–EC5.3**, the stop/go gate.

## 7. What would make the programme fail

EC5 is expected to close with a no-go: torsion is a Lorentz connection, not an
internal Yang–Mills connection.  If so, Einstein–Cartan remains a legitimate
modified theory of gravity, but it does not explain the origin of QCD.  A
positive result would require exhibiting an additional bundle map that is
forced by the theory, not inserted by hand.
