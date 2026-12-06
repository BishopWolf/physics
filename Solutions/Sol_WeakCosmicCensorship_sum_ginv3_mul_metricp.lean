import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The defining relation of the inverse metric, with the metric index on the left. -/
theorem solution (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x e d * h x e c = if d = c then 1 else 0 := by
  have hbase : ∀ d c : Fin 3, (∑ e : Fin 3, ginv3 h x d e * h x e c)
      = if d = c then 1 else 0 := by
    intro d c
    have h' := Matrix.nonsing_inv_mul (h x) hdet
    have hdc := congrFun (congrFun h' d) c
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc
  have hsym' : ∀ d e : Fin 3, ginv3 h x d e = ginv3 h x e d := by
    intro d e
    have hT : Matrix.transpose (h x) = h x := by
      ext u v
      exact hsym v u
    calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
      _ = (Matrix.transpose (h x))⁻¹ d e := by rw [hT]
      _ = Matrix.transpose ((h x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
      _ = ((h x)⁻¹) e d := rfl
      _ = ginv3 h x e d := rfl
  rw [← hbase d c]
  exact Finset.sum_congr rfl fun e _ => by rw [hsym' e d]

end WeakCosmicCensorship
