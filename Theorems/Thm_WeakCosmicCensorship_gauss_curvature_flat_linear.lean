import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The Gauss equation for an affine slice of flat spacetime: every term of the identity is zero. -/
theorem gauss_curvature_flat_linear (G : Matrix (Fin 4) (Fin 4) ℝ) (M : Coords3 →L[ℝ] Coords)
    (n : Coords3 → Coords) (x : Coords3) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower (fun _ => G) A B C D (M x) * jac34 (⇑M) x A a * jac34 (⇑M) x B b
        * jac34 (⇑M) x C c * jac34 (⇑M) x D d)
      = (∑ e : Fin 3, inducedMetric (fun _ => G) (⇑M) x a e
          * riemann3 (inducedMetric (fun _ => G) (⇑M)) e b c d x)
        + secondFundForm (fun _ => G) (⇑M) n x a c
          * secondFundForm (fun _ => G) (⇑M) n x b d
        - secondFundForm (fun _ => G) (⇑M) n x a d
          * secondFundForm (fun _ => G) (⇑M) n x b c := by
  sorry
end WeakCosmicCensorship
