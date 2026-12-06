import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The Christoffel symbol of a metric that does not vary with the point vanishes. -/
theorem christoffel_eq_zero_of_const (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (x : Coords) :
    christoffel (fun _ => G) a b c x = 0 := by
  sorry
end WeakCosmicCensorship
