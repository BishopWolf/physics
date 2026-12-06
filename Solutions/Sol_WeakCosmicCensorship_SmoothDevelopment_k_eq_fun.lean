import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
import Definitions.Def_WCC_SmoothDevelopment

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The second fundamental form of a smooth development is the one defined by its normal. -/
theorem solution {h k : Field3} (D : SmoothDevelopment h k) :
    k = secondFundForm D.g D.ι D.n := by
  funext x a b
  exact D.k_eq x a b
