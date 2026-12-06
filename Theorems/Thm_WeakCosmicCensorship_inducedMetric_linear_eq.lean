import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The induced metric of an affine embedding is constant along the slice. -/
theorem inducedMetric_linear_eq (G : Matrix (Fin 4) (Fin 4) ℝ) (M : Coords3 →L[ℝ] Coords) (x : Coords3) (a b : Fin 3) :
    inducedMetric (fun _ => G) (⇑M) x a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * M (dir3 a) A * M (dir3 b) B := by
  sorry
end WeakCosmicCensorship
