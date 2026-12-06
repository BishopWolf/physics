import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The three-dimensional Christoffel symbol of a metric that does not vary with the point
vanishes. -/
theorem christoffel3_eq_zero_of_const (H : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3) (x : Coords3) :
    christoffel3 (fun _ => H) a b c x = 0 := by
  sorry
end WeakCosmicCensorship
