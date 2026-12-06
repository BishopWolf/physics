import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The defining relation of the inverse metric, in summation form. -/
theorem sum_ginv3_mul_metric (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
  sorry

end WeakCosmicCensorship
