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
