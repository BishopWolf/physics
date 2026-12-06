# Gravitation (Lean 4 + Mathlib)

Downstream formalisation of general relativity. The development itself lives in
Physlib's unmerged `gravity` branch; this repository depends on `physlib` and
vendors the branch's 69 GR modules under `vendor/` until they are merged. The
umbrella module `Gravitation.lean` imports them (plus `IncompressibleSphere`
from the dependency) under the `Gravitation.Relativity.General.*` path. A local
`Gravitation.KretschmannTotal` addendum removes the remaining `r ≠ 0` from the
frame Kretschmann theorems; nothing else is local.

Pinned to Lean `v4.36.0` and Mathlib `v4.36.0` (`lean-toolchain`,
`lakefile.toml`). Build with:

```sh
lake exe cache get
lake build
```

See the top-level `README.md` for the full layout, `vendor/README.md` for
provenance and removal, and `Proof-Status.md` for the declaration census.

## What is here

* The static spherically symmetric pipeline: metric, inverse, Christoffel,
  Riemann, Ricci, scalar and Einstein tensors, with the Schwarzschild and
  Schwarzschild–de Sitter solutions, their Kretschmann invariants and Weyl
  components.
* Kerr, Reissner–Nordström, FLRW and linearized gravity.
* The `Modified` subtree: Einstein–Cartan, teleparallel/TEGR, Kaluza–Klein,
  Lovelock/Gauss–Bonnet, Einstein–Aether, massive gravity, PPN, Brans–Dicke,
  `f(R)`/Starobinsky, chameleon screening, MOND, MOG, TeVeS, Nordström,
  Galileon and Ostrogradsky — field equations or exact reductions where the
  module provides them, structural laws otherwise.
* Conservation: the contracted Bianchi identity is **proved** for the frame
  Einstein space (`sds_frame_bianchi`), not assumed, and
  `sds_frame_einstein_conserved` derives `∇·G = 0`. The generic `CurvDeriv`
  lemmas take the identity as a parameter because no covariant derivative for
  an arbitrary bundle is formalised.
* The ADM constraints and the coordinate pipeline that feeds the Vulkan
  numerical pass.
* The ingoing Eddington–Finkelstein chart metric and inverse
  (`Gravitation/EddingtonFinkelstein.lean`), including a bundled
  `MetricTensor 4` at `r = 2M` with no `f ≠ 0` hypothesis.

## Conventions

Metric signature `(−, +, +, +)`. `Ric_{ij} = R^k{}_{ikj}`,
`R = g^{ij}Ric_{ij}`, `G_{ij} = Ric_{ij} − ½ R g_{ij}`, units with `c = G = 1`
so the field equations read `G = 8πT`.

## Scope

Everything is pointwise in a coordinate chart: there is no smooth manifold
structure, no global existence theory, and no PDE theory. The chart
restrictions of the metric-level theorems are listed in the paper's §6, which
records the Eddington–Finkelstein removal of the horizon condition.

## Goal of `Gravitation/WeakCosmicCensorship/`

This subtree is the part of the development that is meant to be ported to Physlib:
the chart-level formulation of a spacetime and its initial-value problem, together
with the curvature algebra that the constraint equations need.  It is the library
copy of the material published on prove2me under `StrongCosmicCensorship` and
`WeakCosmicCensorship`; the platform copies are `../Definitions/` and
`../Theorems/`, and the two must agree.

## Objectives of `Gravitation/WeakCosmicCensorship/`

- `CoordinateFramework` — coordinates, metric, inverse, connection, chart
  curvature, and the causal and hyperbolicity predicates.
- `InitialData` — the three-dimensional slice: metric, connection, Riemann,
  covariant derivative, and the constraint functionals.
- `Spacetime` — the Jacobian, induced metric and second fundamental form of an
  embedded slice, and a development from initial data.
- `SmoothDevelopment` — a development that carries its unit normal as data, which
  is what makes the second fundamental form differentiable.
- `ChartCalculus`, `Bridge`, `FlatSlice`, `AffineSlice`, `Symmetry`,
  `MetricCompatibility`, `Divergence`, `Momentum`, `Bianchi`, `PairExchange`,
  `PairChart`, `Hamiltonian` — the proved curvature algebra: the degenerate cases
  of the Gauss equation, metric compatibility, the Bianchi identity, pair
  exchange, and the passage from Gauss and Codazzi to the constraint equations.

Every module in the subtree has a module doc with the section headings this
repository requires, carries no `sorry`, and is imported from `../Gravitation.lean`
in sorted order.
