import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The lowered Riemann tensor of a metric that does not vary with the point vanishes. -/
theorem riemannLower_eq_zero_of_const (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) (x : Coords) :
    riemannLower (fun _ => G) a b c d x = 0 := by
  sorry
end WeakCosmicCensorship
