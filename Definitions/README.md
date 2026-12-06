# Definitions published on prove2me

One file per platform definition, named `Def_<definition_name>.lean`, holding the
definitions a platform object imports: the metric, inverse, connection,
extrinsic curvature and curvature objects of a chart, with only structural
lemmas, no proofs of substance.

These files are not library modules and are not built by the repository; the
library is `gravitation/`. They are compiled against the platform environment
(Lean v4.33.1, Mathlib `0df444a`) where they are published, and a theorem on the
platform reaches them through `import Definitions.Def_<definition_name>`.

The proofs that use them are in `../Solutions/`, and the statements of the
corresponding theorems are in `../Theorems/`.

## Goal

Hold, for every object published on prove2me, the exact definitions that object
imports, so that the published statement of a theorem can be reproduced from this
repository alone, without the platform.

## Objectives

- One file per published definition, named after the platform object.
- Definitions and structural facts only.  No target is proved here: a document
  that would carry the physics of a target belongs in `../Solutions/`, and a
  statement belongs in `../Theorems/`.
- Stay in step with the platform.  When a definition is re-issued, this file
  changes in the same commit that records the change in `../docs/Task-List.md`.
- Mirror `../gravitation/Gravitation/WeakCosmicCensorship/`, which is where these
  definitions go when they are ported to Physlib.  The two copies must agree: a
  change here is mirrored there, and a change in the library's copy is mirrored
  back here.

## Rules

- No `sorry`, no `axiom`, no `True`-valued fields, no trailing whitespace, and a
  docstring on every definition; see `../AGENTS.md`.
- A definition the library needs but no published object imports does not belong
  here.  It belongs in the library, which is free to define more than the
  platform holds.

| file | definition | published as |
| --- | --- | --- |
| `Def_wcc_spacetime.lean` | `jac34`, `inducedMetric`, `secondFundForm`, causal predicates, `Development`, `IsMaximalDevelopment` | `wcc_spacetime` |
| `Def_wcc_connD.lean` | `connD`, `connDMat`, the covariant derivative of the Jacobian along a slice | `wcc_connD` |

`wcc_connD` is published before any theorem that names `connD`; the theorem statements in
`../Theorems/` import `Definitions.Def_wcc_connD`, and the proofs in `../Solutions/` begin from the
same import.
