import Mathlib
import Definitions.Def_scc_coordinate_framework

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The four-dimensional chain rule for the chart derivative. -/
theorem pd_comp (a : Fin 4) (φ : Coords → ℝ) (F : Coords → Coords) (x : Coords)
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pd a (fun y => φ (F y)) x = ∑ A : Fin 4, pd A φ (F x) * jac F x A a := by
  sorry

end WeakCosmicCensorship
