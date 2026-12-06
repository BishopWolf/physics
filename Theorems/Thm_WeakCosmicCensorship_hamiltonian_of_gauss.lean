import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- Contracting the Gauss equation twice with the inverse induced metric gives the
Hamiltonian constraint. -/
theorem hamiltonian_of_gauss (g : MetricField) (ι n : Coords3 → Coords) (x : Coords3)
    (h k : Field3)
    (hGauss : ∀ a b c d : Fin 3,
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = (∑ e : Fin 3, h x a e * riemann3 h e b c d x)
          + (k x a c * k x b d - k x a d * k x b c))
    (hvac : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d *
          (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d)) = 0)
    (hscalar : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d * (∑ e : Fin 3, h x a e * riemann3 h e b c d x)) = scalarCurvature3 h x)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    scalarCurvature3 h x + (tr3 h k x) ^ 2 - kNormSq3 h k x = 0 :=
  sorry

end WeakCosmicCensorship
