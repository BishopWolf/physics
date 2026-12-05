# Solutions sent to prove2me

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
| `Sol_AdaptedSlicing_Decomposition.lean` | the whole adapted-slicing development in one file, the source the five solutions above are cut from | reference |

Each solution file is self-contained apart from the platform definition modules
named in its header, and each records the statement it proves.
