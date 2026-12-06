import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- Contracting the Codazzi equation with the inverse induced metric gives the momentum
constraint of the slice. -/
theorem momentum_of_codazzi (g : MetricField) (ι n : Coords3 → Coords) (x : Coords3)
    (h k : Field3) (b : Fin 3)
    (hCodazzi : ∀ a c : Fin 3,
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * n x D)
        = covDeriv3 h k a b c x - covDeriv3 h k b a c x)
    (hvac : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * n x D)) = 0)
    (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a)
    (htrace : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x)
        = pd3 b (fun y => tr3 h k y) x) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x)
      - pd3 b (fun y => tr3 h k y) x = 0 :=
  sorry

end WeakCosmicCensorship
