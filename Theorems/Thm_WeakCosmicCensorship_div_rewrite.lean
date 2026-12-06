import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The divergence written with the contracted index on the derivative. -/
theorem div_rewrite (h k : Field3) (x : Coords3)
    (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a) (b : Fin 3) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k a b c x)
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x := by
  sorry
end WeakCosmicCensorship
