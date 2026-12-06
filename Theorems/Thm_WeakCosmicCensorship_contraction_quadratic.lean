import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The quadratic contraction of two symmetric spatial tensors. -/
theorem contraction_quadratic (h k : Field3) (x : Coords3)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x a c * ginv3 h x b d * (k x a c * k x b d - k x a d * k x b c))
      = (tr3 h k x) ^ 2 - kNormSq3 h k x := by
  sorry
end WeakCosmicCensorship
