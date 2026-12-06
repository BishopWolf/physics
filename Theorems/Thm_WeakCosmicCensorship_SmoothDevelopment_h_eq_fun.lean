import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
import Definitions.Def_WCC_SmoothDevelopment

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The first fundamental form of a smooth development is its induced metric, as functions. -/
theorem SmoothDevelopment.h_eq_fun {h k : Field3} (D : SmoothDevelopment h k) :
    h = inducedMetric D.g D.ι := by
  sorry
end WeakCosmicCensorship
