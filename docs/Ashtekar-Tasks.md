# The Ashtekar Programme

*Tasks A1–A5: is Ashtekar variables a bridge from GR to Yang–Mills, or the reverse?*

> **Scope.** Ashtekar variables rewrite general relativity as a gauge theory of
> a spatial connection.  They do not derive an internal Yang–Mills theory from
> GR.  These tasks make the direction of the bridge precise and isolate the
> point at which the gauge group is tied to the spatial frame rather than to an
> internal colour bundle.

## 1. Why this order

The programme has one structural question:

> Is the Ashtekar connection an internal gauge connection, or a connection on
> the spatial frame bundle?

The expected answer is the second.  A1–A3 build the triad, connection and
constraints.  A4 identifies the curvature with a gauge curvature.  A5 is the
no-go/direction gate: the construction goes from GR to a gauge-like formulation,
not from an internal Yang–Mills theory to GR.

Dependency graph:

```text
A1 ──> A2 ──> A3
        └──> A4 ──> A5
```

A1 and A4 can start together once the triad is defined.  A5 is the stop/go task.

## 2. Conventions

The spatial metric is \(q_{ab}\), the triad is \(e^a_i\), and the densitised
triad is \(\tilde E^a_i=\sqrt{\det q}\,e^a_i\).  The spin connection is
\(\Gamma^i_a\), the extrinsic curvature is \(K^i_a\), and the Barbero–Immirzi
parameter is \(\gamma\).  The Ashtekar–Barbero connection is

\[
  A^i_a=\Gamma^i_a+\gamma K^i_a.
\]

Its curvature is

\[
  F^i_{ab}=\partial_aA^i_b-\partial_bA^i_a+\epsilon^i{}_{jk}A^j_aA^k_b.
\]

## 3. Task ledger

| Id | Task | Closing statement | Depends on | Size |
| --- | --- | --- | --- | --- |
| A1 | Triad and metric | The densitised triad determines the spatial metric and is invertible on the nondegenerate locus | — | small |
| A2 | Ashtekar connection | The connection \(A=\Gamma+\gamma K\) and its canonical pair with the densitised triad satisfy the stated Poisson brackets | A1 | medium |
| A3 | Constraints | The Gauss, diffeomorphism and Hamiltonian constraints are derived and their algebra is stated | A2 | large |
| A4 | Curvature and gauge structure | The curvature \(F(A)\) is a gauge curvature for the spatial \(SU(2)\) frame connection, not an internal colour connection | A3 | medium |
| A5 | Direction no-go | The reconstruction goes from Ashtekar data to a four-dimensional metric; it does not produce an internal Yang–Mills bundle or a mass gap | A4 | medium |

## 4. Task statements

### A1 — triad and metric

**Closing statement.** On the nondegenerate locus,

\[
  q^{ab}=\tilde E^a_i\tilde E^b_i/\det\tilde E,
\]

and the map from a nondegenerate densitised triad to a spatial metric is
well-defined and invertible up to the local \(SU(2)\) frame rotation.

**Why first.** Every later object is built from the triad.

### A2 — Ashtekar connection

**Closing statement.** The Ashtekar–Barbero connection is a connection on the
spatial \(SU(2)\) frame bundle, and the pair \((A^i_a,\tilde E^a_i)\) has the
canonical Poisson bracket

\[
  \{A^i_a(x),\tilde E^b_j(y)\}=8\pi G\gamma\,\delta^i_j\delta^b_a\delta(x,y).
\]

**Why.** This is the precise sense in which GR is written as a gauge theory.

### A3 — constraints

**Closing statement.** The Gauss constraint \(G_i\), the diffeomorphism
constraint \(V_a\) and the Hamiltonian constraint \(H\) are derived from the
Einstein–Hilbert action, and their Poisson algebra has the stated closure.

**Why.** The constraints are the dynamics.  Without them the connection is only
a kinematical gauge field.

### A4 — curvature and gauge structure

**Closing statement.** The curvature \(F(A)\) transforms as a connection
curvature under spatial \(SU(2)\) frame rotations.  The group acts on the
internal frame indices \(i\), which are tied to the spatial triad; it is not an
independent internal colour group of the Standard Model.

**Why.** This is where the Yang–Mills resemblance is strongest and where the
index interpretation matters.

### A5 — direction no-go

**Closing statement.** The reconstruction map

\[
  (A,\tilde E)\longmapsto q
\]

produces a spatial metric and, with the lapse and shift, a four-dimensional
metric.  It does not produce a principal bundle with an independent internal
structure group, nor a quantum measure on that bundle, nor a mass gap.  The
construction is therefore a reformulation of GR, not a derivation of an
internal Yang–Mills theory.

**Why.** This is the stop/go gate.  If A5 closes as expected, Ashtekar variables
belong to the “GR as a gauge theory” direction, not to the “Yang–Mills from GR”
direction.

## 5. Subtask ledger

### A1 — triad and metric

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| A1.1 | Triad | The triad and its inverse are defined on the nondegenerate locus | — |
| A1.2 | Densitised triad | The densitised triad and its determinant are defined | A1.1 |
| A1.3 | Metric reconstruction | The spatial metric is reconstructed from the densitised triad | A1.2 |
| A1.4 | Frame rotations | A local \(SU(2)\) rotation leaves the metric unchanged | A1.3 |

### A2 — connection and canonical pair

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| A2.1 | Spin connection | The spin connection of the triad is defined | A1.1 |
| A2.2 | Ashtekar connection | \(A=\Gamma+\gamma K\) is defined | A2.1 |
| A2.3 | Canonical pair | The densitised triad is conjugate to the Ashtekar connection | A2.2 |
| A2.4 | Poisson brackets | The stated canonical bracket holds | A2.3 |

### A3 — constraints

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| A3.1 | Gauss constraint | The Gauss constraint generates frame rotations | A2.2 |
| A3.2 | Diffeomorphism constraint | The spatial diffeomorphism constraint is derived | A2.2 |
| A3.3 | Hamiltonian constraint | The Hamiltonian constraint is derived | A3.1, A3.2 |
| A3.4 | Constraint algebra | The three constraints close under the Poisson bracket | A3.3 |

### A4 — curvature and gauge structure

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| A4.1 | Curvature | The curvature of \(A\) is computed | A2.2 |
| A4.2 | Gauge transformation | The curvature transforms in the adjoint of the spatial \(SU(2)\) | A4.1 |
| A4.3 | Internal versus frame | The \(SU(2)\) indices are frame indices, not internal colour indices | A4.2 |

### A5 — direction no-go

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| A5.1 | Reconstruction | The map from Ashtekar data to a four-dimensional metric is defined | A1.3, A2.2 |
| A5.2 | No internal bundle | The reconstruction does not produce an independent internal principal bundle | A5.1 |
| A5.3 | No mass gap | The reconstruction does not by itself produce a quantum mass gap | A5.1 |

## 6. First proof order

1. **A1.1–A1.4**.
2. **A2.1–A2.4**.
3. **A3.1–A3.4**.
4. **A4.1–A4.3**, then **A5.1–A5.3**, the stop/go gate.

## 7. What would make the programme fail

A5 is expected to close with the direction no-go: Ashtekar variables reformulate
GR as a gauge theory but do not produce an internal Yang–Mills bundle, a
continuum measure, or a mass gap.  A positive result would require a canonical
map from Ashtekar data to a separate internal bundle that is not already present
in the spatial frame.
