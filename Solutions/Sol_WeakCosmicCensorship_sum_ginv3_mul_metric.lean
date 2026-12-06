import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The defining relation of the inverse metric, in summation form. -/
theorem solution (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (h x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc

end WeakCosmicCensorship
