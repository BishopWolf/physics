import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
import Definitions.Def_WCC_SmoothDevelopment

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The first fundamental form of a smooth development is the induced metric. -/
theorem solution {h k : Field3} (D : SmoothDevelopment h k) :
    h = inducedMetric D.g D.ι := by
  funext x a b
  exact D.h_eq x a b
