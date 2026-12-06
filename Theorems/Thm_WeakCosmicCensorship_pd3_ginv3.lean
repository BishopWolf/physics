import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The chart derivative of the inverse slice metric: differentiating `h⁻¹ h = 1` gives
`∂_a (h⁻¹)^{ib} = -∑_{j,k} (h⁻¹)^{ik} (∂_a h_{kj}) (h⁻¹)^{jb}`. -/
theorem pd3_ginv3 (h : Field3) (x : Coords3)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a i b : Fin 3) :
    pd3 a (fun y => ginv3 h y i b) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
  sorry

end WeakCosmicCensorship
