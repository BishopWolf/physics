# The Gauge/Gravity Programme

*Tasks GG1–GG5: extracting a mass-gap mechanism from a gravitational dual*

> **Scope.** Gauge/gravity duality is not a derivation of pure four-dimensional
> Yang–Mills.  It is a duality between a gauge theory and a higher-dimensional
> gravitational theory in a different asymptotic setting.  These tasks isolate
> what the duality can supply — a geometric mechanism for a gap and an area law
> — and where it falls short of the Clay statement.

## 1. Why this order

The programme has one question:

> Can a gravitational dual produce a positive mass gap for a gauge theory
> without assuming the answer?

GG1 fixes the dictionary.  GG2 and GG3 are the two concrete mechanisms: a
warped throat or hard wall for the gap, and a minimal surface for the area law.
GG4 is the limitation gate: the dual is not pure Yang–Mills on \(\mathbb R^4\).
GG5 compares the model with lattice data.

Dependency graph:

```text
GG1 ──> GG2 ──> GG4
  └──> GG3 ──> GG4 ──> GG5
```

GG1 and GG3 can start together.  GG4 is the stop/go task.

## 2. Conventions

The bulk is asymptotically AdS\(_{d+1}\) with metric

\[
  ds^2=\frac{L^2}{z^2}\bigl(dz^2+\eta_{\mu\nu}dx^\mu dx^\nu\bigr)
\]

in Poincaré coordinates, or a warped deformation with warp factor
\(e^{2A(z)}\).  The boundary gauge theory lives on \(\mathbb R^{1,d-1}\).
The holographic coordinate \(z\) is interpreted as an energy scale, with the
UV at \(z\to0\) and the IR at large \(z\).

A hard wall is a cut-off \(z\le z_0\); a soft wall is a warp factor that
suppresses the IR region smoothly.

## 3. Task ledger

| Id | Task | Closing statement | Depends on | Size |
| --- | --- | --- | --- | --- |
| GG1 | Holographic dictionary | The bulk metric, boundary operators and the prescription for two-point functions are fixed for the model | — | medium |
| GG2 | Holographic mass gap | For a specified hard-wall or soft-wall background, the gauge-mode spectrum has a positive bottom | GG1 | medium |
| GG3 | Wilson-loop area law | For a specified bulk geometry, the holographic Wilson loop is computed by a minimal surface and obeys an area law | GG1 | medium |
| GG4 | Limitation gate | The model is not pure four-dimensional Yang–Mills on \(\mathbb R^4\): it has a different asymptotic geometry, a large-\(N\)/strong-coupling limit, and usually extra fields | GG2, GG3 | medium |
| GG5 | Lattice benchmark | The model's glueball spectrum and string tension are compared with lattice Yang–Mills in a stated range of parameters | GG4 | small |

## 4. Task statements

### GG1 — holographic dictionary

**Closing statement.** For the specified bulk geometry, the boundary source
\(J(x)\), the dual operator \(O(x)\), and the prescription

\[
  \langle O(x)O(y)\rangle
  =\frac{\delta^2S_{\text{bulk}}}{\delta J(x)\delta J(y)}
\]

are defined, and the bulk field has the stated asymptotic behaviour near the
boundary.

**Why first.** Without a dictionary the “dual” is only an analogy.

### GG2 — holographic mass gap

**Closing statement.** For a specified warp factor, the gauge-field mode
equation reduces to a one-dimensional Sturm–Liouville problem.  For the
hard-wall case \(z\le z_0\), the spectrum is discrete and its first eigenvalue
is positive:

\[
  m_1^2>0.
\]

**Why.** This is the concrete mechanism the programme contributes: a geometric
IR cut-off produces a gap.

### GG3 — Wilson-loop area law

**Closing statement.** The holographic Wilson loop is the exponential of the
regularised minimal-surface area,

\[
  \langle W(C)\rangle\sim e^{-S_{\text{min}}(C)},
\]

and for a rectangular loop of sides \(T,R\) in the specified confining
geometry,

\[
  S_{\text{min}}\sim \sigma TR
\]

at large \(T,R\), with \(\sigma>0\).

**Why.** This is the geometric counterpart of confinement and the area law.
It is a model computation, not a proof for pure Yang–Mills.

### GG4 — limitation gate

**Closing statement.** The dual model has at least one of the following
features absent from the Clay statement:

1. a negative cosmological constant or a warped asymptotic region;
2. a large-\(N\) or strong-coupling limit;
3. additional fields or supersymmetry;
4. a boundary CFT rather than pure Yang–Mills on \(\mathbb R^4\).

Therefore the model does not by itself prove the Yang–Mills existence and mass
gap statement.

**Why.** This is the stop/go gate.  The programme can supply a mechanism; it
cannot be presented as a proof of the Clay problem.

### GG5 — lattice benchmark

**Closing statement.** For a stated range of the model parameters, the
holographic glueball masses and string tension are compared with lattice
Yang–Mills values, with the conversion of units and the regime of validity
recorded.

**Why.** A model that cannot be compared with lattice data is not yet a
physical bridge.

## 5. Subtask ledger

### GG1 — dictionary

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| GG1.1 | Bulk metric | The asymptotically AdS or warped metric is defined | — |
| GG1.2 | Boundary data | The boundary source and dual operator are defined | GG1.1 |
| GG1.3 | Two-point prescription | The boundary two-point function is expressed through the bulk action | GG1.2 |

### GG2 — mass gap

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| GG2.1 | Mode ansatz | The gauge-field mode is separated into boundary and radial parts | GG1.1 |
| GG2.2 | Mode equation | The radial profile satisfies the stated Sturm–Liouville equation | GG2.1 |
| GG2.3 | Hard-wall spectrum | The hard-wall spectrum is discrete with \(m_1^2>0\) | GG2.2 |
| GG2.4 | Soft-wall comparison | The soft-wall warp factor is checked against the hard-wall limit | GG2.3 |

### GG3 — area law

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| GG3.1 | Wilson loop | The holographic Wilson loop is defined | GG1.1 |
| GG3.2 | Minimal surface | The regularised minimal-surface action is computed | GG3.1 |
| GG3.3 | Area law | The large-\(T,R\) behaviour is \(\sigma TR\) with \(\sigma>0\) | GG3.2 |

### GG4 — limitations

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| GG4.1 | Asymptotics | The bulk is not asymptotically \(\mathbb R^4\) | GG1.1 |
| GG4.2 | Limit regime | The large-\(N\)/strong-coupling and extra-field assumptions are recorded | GG4.1 |
| GG4.3 | Clay gap | The model does not satisfy the hypotheses of the pure Yang–Mills target | GG4.2 |

### GG5 — benchmark

| Id | Deliverable | Closing statement | Needs |
| --- | --- | --- | --- |
| GG5.1 | Unit conversion | The model parameters are mapped to lattice units | GG4.3 |
| GG5.2 | Spectrum comparison | The glueball ratios are compared with lattice values | GG5.1 |
| GG5.3 | Validity range | The parameter range in which the comparison is meaningful is stated | GG5.2 |

## 6. First proof order

1. **GG1.1–GG1.3**.
2. **GG2.1–GG2.4** and **GG3.1–GG3.3** in parallel.
3. **GG4.1–GG4.3**, the limitation gate.
4. **GG5.1–GG5.3**.

## 7. What would make the programme fail

GG4 is expected to close with a limitation: the dual model is not pure
four-dimensional Yang–Mills on \(\mathbb R^4\).  If so, gauge/gravity remains a
source of mechanisms and model-building, not a proof of the Millennium
statement.  A positive result would require a duality whose boundary theory is
exactly pure Yang–Mills and whose bulk computation is under mathematical
control — neither of which is presently available.
