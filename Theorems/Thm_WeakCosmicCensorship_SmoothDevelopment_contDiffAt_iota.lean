import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
import Definitions.Def_WCC_SmoothDevelopment

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The embedding of a smooth development is twice differentiable at every point. -/
theorem SmoothDevelopment.contDiffAt_iota {h k : Field3} (D : SmoothDevelopment h k) (x : Coords3) :
    ContDiffAt ℝ 2 D.ι x :=
  sorry
end WeakCosmicCensorship
