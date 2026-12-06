import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The double contraction of the lowered three-dimensional Riemann tensor with the inverse metric
is the scalar curvature. -/
theorem scalar_contraction_lowered3 (h : Field3) (x : Coords3)
    (hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d * (∑ e : Fin 3, h x a e * riemann3 h e b c d x))
      = scalarCurvature3 h x := by
  sorry

end WeakCosmicCensorship
