import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The covariant derivative of a symmetric two-tensor is symmetric in its tensor indices. -/
theorem solution (h k : Field3) (x : Coords3)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a) (a b c : Fin 3) :
    covDeriv3 h k a b c x = covDeriv3 h k a c b x := by
  have h1 : pd3 a (fun y => k y b c) x = pd3 a (fun y => k y c b) x := by
    congr 1
    funext y
    exact hk y b c
  have e1 : (∑ d : Fin 3, christoffel3 h d a b x * k x d c)
      = ∑ d : Fin 3, christoffel3 h d a b x * k x c d :=
    Finset.sum_congr rfl fun d _ => by rw [hk x d c]
  have e2 : (∑ d : Fin 3, christoffel3 h d a c x * k x b d)
      = ∑ d : Fin 3, christoffel3 h d a c x * k x d b :=
    Finset.sum_congr rfl fun d _ => by rw [hk x b d]
  simp only [covDeriv3, h1, e1, e2]
  ring

end WeakCosmicCensorship
