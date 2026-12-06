# Solutions sent to prove2me

## Goal

Keep every proof that has been sent to the platform, so that an accepted proof can
be re-read and re-checked here, and so that a solution can be rebuilt if the
platform's environment changes.

## Objectives

- One file per submission, `Sol_<object>.lean`, self-contained against the
  platform preamble.
- The file must be the one that was accepted: same statement, same proof.  What is
  recorded in the table below is what was actually submitted.
- An accepted submission is not edited afterwards.  A correction is a new
  submission, with its own row.

Final artefacts, one file per platform object, kept here so that what was sent can
be read and re-checked.  They are not library modules and are not built by the
repository.

The definitions a platform object imports are in `../Definitions/`, one file per
definition (`Def_*.lean`); the statement of each theorem is in `../Theorems/`
(`Thm_<theorem_name>.lean`). Only the proofs are here.

| File | Platform object | Status |
| --- | --- | --- |
| `Sol_StressEnergy_DivergenceFree_Chart.lean` | theorem `EinsteinFieldEquations.stress_energy_divergence_free_chart`, submission `283836fd` | accepted |
| `Sol_Schwarzschild_Interior_Coordinate_Frame_Contraction.lean` | theorem `StrongCosmicCensorship.schwarzschild_interior_coordinate_frame_contraction`, submission `af516ec7` | accepted |
| `Sol_Kerr_Boyer_Lindquist_Ricci_Agreement.lean` | theorem `KerrBL.ricciOf_eq_physlib_boyer_lindquist_ricci`, submission `dae5e2cc` | accepted |
| `Sol_AdaptedSlicing_MomentumConstraint.lean` | theorem `GeneralRelativity.momentum_constraint`, submission `112391ff` | accepted |
| `Sol_Adapted_adaptedRiemann_spatial.lean` | theorem `GeneralRelativity.adaptedRiemann_spatial` (Gauss relation), submission `82292bc1` | accepted |
| `Sol_Adapted_adaptedRiemann_0_spatial_spatial_spatial.lean` | theorem `GeneralRelativity.adaptedRiemann_0_spatial_spatial_spatial` (Codazzi–Mainardi), submission `9b4a2ebc` | accepted |
| `Sol_Adapted_adaptedRicci_spatial.lean` | theorem `GeneralRelativity.adaptedRicci_spatial`, submission `b94182eb` | accepted |
| `Sol_Adapted_adaptedScalar_eq.lean` | theorem `GeneralRelativity.adaptedScalar_eq`, submission `35e859a1` | accepted |
| `Sol_Linearized_linearizedRiemann_gauge_invariant.lean` | theorem `GeneralRelativity.Linearized.linearizedRiemann_gauge_invariant`, submission `623edb4a` | accepted |
| `Sol_Linearized_linearizedRicci_gauge_invariant.lean` | theorem `GeneralRelativity.Linearized.linearizedRicci_gauge_invariant`, submission `efdfb0c2` | accepted |
| `Sol_Linearized_linearizedEinstein_gauge_invariant.lean` | theorem `GeneralRelativity.Linearized.linearizedEinstein_gauge_invariant`, submission `b5771523` | accepted |
| `Sol_Linearized_ttWave_linearizedEinstein_zero.lean` | theorem `GeneralRelativity.Linearized.ttWave_linearizedEinstein_zero`, submission `6e516db7` | accepted |
| `Sol_EquivalencePrinciple_local_minkowski_first_order.lean` | theorem `EquivalencePrinciple.local_minkowski_first_order`, submission `b9905588` | accepted |
| `Sol_AdaptedSlicing_Decomposition.lean` | the whole adapted-slicing development in one file, the source the five solutions above are cut from | reference |

Each solution file is self-contained apart from the platform definition modules
named in its header, and each records the statement it proves.

## Prepared or submitted, in the T30/T31 chain

| File | Platform object | Status |
| --- | --- | --- |
| `Sol_WeakCosmicCensorship_pd3_metric_eq_christoffel.lean` | `WeakCosmicCensorship.pd3_metric_eq_christoffel` (target `7bb4c34e-b284-538c-b8ef-563ea8df7a33`) | submitted `a50308e5-c6bb-465a-86e5-e8cdef2f3941`, PENDING; earlier `c0abaa9a` WA (namespaced `solution`), superseded |
| `Sol_WeakCosmicCensorship_christoffel_symm_slice.lean` | `WeakCosmicCensorship.christoffel_symm_slice` (target `a0415d5f-8eb7-5332-9783-8b928599f8f7`) | submitted `c32a68b8-b90b-4d29-9d69-f52b25728ce5`, PENDING; earlier `d26bd62d` superseded before verification |
| `Sol_WeakCosmicCensorship_pd_metric_eq_christoffel_local.lean` | `WeakCosmicCensorship.pd_metric_eq_christoffel_local` (target `b5806849-c0e3-5e12-be75-c636afa467fc`) | submitted `181edcac-704b-4a83-80e8-552f5585831e`, PENDING; earlier `9856b63a` superseded before verification |
| `Sol_WeakCosmicCensorship_pd3_pd3_comm.lean` | `WeakCosmicCensorship.pd3_pd3_comm` (target `bf73686f-1424-543c-80b9-515e51709233`) | submitted `d18d31ab-91b3-40eb-af4c-72886f97aeb4`, PENDING |
| `Sol_WeakCosmicCensorship_pd3_jac34_comm.lean` | `WeakCosmicCensorship.pd3_jac34_comm` (target `1460d175-9139-5f48-a467-b221ef54418f`) | submitted `215fdbfd-3e35-45dc-bb1f-488b8b270bbf`, PENDING |
| `Sol_WeakCosmicCensorship_metric_symm.lean` | `WeakCosmicCensorship.metric_symm` (target `b7475a41-4721-5b13-b874-dfd12edf10d5`) | submitted `7a138626-e8f5-47cb-9a27-746f374d0b48`, PENDING |
| `Sol_WeakCosmicCensorship_connD_symm.lean` | `WeakCosmicCensorship.connD_symm` (target `1858589b-a15f-57ad-9d42-32080466bd52`) | submitted `3cf18270-71d3-4c39-ba22-d3f71219665b`, PENDING |
| `Sol_WeakCosmicCensorship_pd_comp.lean` | `WeakCosmicCensorship.pd_comp` | target publish job `4deae3e4-0a14-4f85-8351-40a70a41aa07` queued |
| `Sol_WeakCosmicCensorship_jac_comp.lean` | `WeakCosmicCensorship.jac_comp` | target publish job `314f1bf6-cddb-4356-a832-42dbe501fe52` queued |
| `Sol_WeakCosmicCensorship_development_isometry_witness_comp.lean` | `WeakCosmicCensorship.development_isometry_witness_comp` (target `9a529f42-7564-57a1-94bf-70c4cbbfcc61`) | **ACCEPTED**, submission `120b916f-a485-4b3b-a366-240c111550bb` |
| `Sol_WeakCosmicCensorship_gauss_formula.lean` | `WeakCosmicCensorship.gauss_formula` (target `2eb69f4e-c56c-59d4-8d83-932a538b49f5`) | **ACCEPTED**, submission `2fef576b-0f4d-44ea-8978-96fa6dca6132`.  The first submission (`4e82271c`) came back WA with `expected token` / ``Unknown identifier `WeakCosmicCensorship.gauss_formula` `` / ``Unknown constant `_check` `` because the file redeclared `connD`/`connDMat`, which the target's `preamble` supplies through `Definitions.Def_wcc_connD`; importing that module and dropping the two local definitions (the same code) makes the check elaborate, and nothing else changed.  A header-free body (`dabff50c`) is a CE: the upload is compiled standalone, so it needs its own imports.  An 88 KB padded probe and a 300-byte one get the same type mismatch, so size is not a factor |
| `Sol_WeakCosmicCensorship_gauss_relation.lean` | `WeakCosmicCensorship.gauss_relation` (target `01f97511-0f5b-522c-b019-770bff3df3ba`) | **ACCEPTED**, submission `818ea4c1-d2a6-4ecd-9dde-1f72c881c776`, the same `connD` redeclaration fixed the same way; the earlier WA is `0f8522ea`, the CE `4197a53a` |
| `Sol_WeakCosmicCensorship_riemann_derivative_contraction.lean` | `WeakCosmicCensorship.riemann_derivative_contraction` (`90d00a3b`) | submitted as `4196dd5f`; the 90-declaration chart-calculus chain with `theorem _root_.solution`, compiling with 0 errors.  Its preamble needs `Definitions.Def_wcc_Wmat`, published as `528ac44a-2957-5a62-9fa6-feef81d483e1` |
| `Sol_WeakCosmicCensorship_riemann_quadratic_contraction.lean` | `WeakCosmicCensorship.riemann_quadratic_contraction` (`dc1381da`) | submitted as `5a0b7b48`; same chain and preamble, compiling with 0 errors |
| `Sol_WeakCosmicCensorship_riemann_pullback_eq_connD_values.lean` | `WeakCosmicCensorship.riemann_pullback_eq_connD_values` (`8ee78b05`) | submitted as `97f0f69c`; same chain and preamble, compiling with 0 errors |

Each statement is in `../Theorems/`; the library proofs are in
`Gravitation.WeakCosmicCensorship.ChartCalculus`, `GaussFormula`, and `DevelopmentIsometry`.
Every solution now declares the verifier-facing name as `theorem _root_.solution`, because the
platform looks up root `solution`; a namespaced `theorem solution` is `WeakCosmicCensorship.solution`
and is rejected with `Unknown identifier 'solution'`.  The published targets
(`pd3_metric_eq_christoffel`, `christoffel_symm_slice`, `pd_metric_eq_christoffel_local`,
`pd3_pd3_comm`, `pd3_jac34_comm`, `metric_symm`) have a clean stored-statement gate: the exact `formal_statement` fetched from the platform, with its
`sorry` replaced by a call to `solution`, compiles in `../prove2me_workspace` with rc = 0.
The other solutions have the same local gate against their `../Theorems/` statements.
