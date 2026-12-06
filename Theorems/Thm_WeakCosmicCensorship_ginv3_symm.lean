import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The inverse of a symmetric matrix is symmetric. -/
theorem ginv3_symm (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d e : Fin 3) :
    ginv3 h x d e = ginv3 h x e d := by
  sorry

end WeakCosmicCensorship
