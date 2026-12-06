import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
import Definitions.Def_WCC_SmoothDevelopment

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The unit normal of a smooth development is `C²`. -/
theorem solution {h k : Field3} (D : SmoothDevelopment h k) (x : Coords3) :
    ContDiffAt ℝ 2 D.n x := by
  have h2 : ContDiff ℝ (2 : ℕ∞) D.n := D.n_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  exact h2.contDiffAt
