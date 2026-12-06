import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
import Definitions.Def_WCC_SmoothDevelopment

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The second fundamental form of a smooth development is the one defined by its normal. -/
theorem SmoothDevelopment.k_eq_fun {h k : Field3} (D : SmoothDevelopment h k) :
    k = secondFundForm D.g D.ι D.n := by
  sorry
end WeakCosmicCensorship
