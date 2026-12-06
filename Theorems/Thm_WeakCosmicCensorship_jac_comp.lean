import Mathlib
import Definitions.Def_scc_coordinate_framework

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The Jacobian of a composition is the product of the Jacobians. -/
theorem jac_comp (F G : Coords → Coords) (x : Coords)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jac (F ∘ G) x = jac F (G x) * jac G x := by
  sorry

end WeakCosmicCensorship
