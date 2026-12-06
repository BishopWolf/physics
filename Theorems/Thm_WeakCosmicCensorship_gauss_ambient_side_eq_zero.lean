import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- For a flat ambient metric the ambient side of the Gauss equation vanishes. -/
theorem gauss_ambient_side_eq_zero (G : Matrix (Fin 4) (Fin 4) ℝ) (ι : Coords3 → Coords)
    (x : Coords3) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower (fun _ => G) A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d) = 0 := by
  sorry
end WeakCosmicCensorship
