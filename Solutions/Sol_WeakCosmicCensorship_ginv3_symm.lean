import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The inverse of a symmetric matrix is symmetric. -/
theorem solution (h : Field3) (x : Coords3) (_hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d e : Fin 3) :
    ginv3 h x d e = ginv3 h x e d := by
  have hT : Matrix.transpose (h x) = h x := by
    ext a b
    exact hsym b a
  calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
    _ = (Matrix.transpose (h x))⁻¹ d e := by rw [hT]
    _ = Matrix.transpose ((h x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((h x)⁻¹) e d := rfl
    _ = ginv3 h x e d := rfl

end WeakCosmicCensorship
