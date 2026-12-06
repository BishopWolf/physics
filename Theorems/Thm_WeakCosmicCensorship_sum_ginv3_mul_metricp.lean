import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The defining relation of the inverse metric, with the metric index on the left. -/
theorem sum_ginv3_mul_metric' (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x e d * h x e c = if d = c then 1 else 0 := by
  sorry
end WeakCosmicCensorship
