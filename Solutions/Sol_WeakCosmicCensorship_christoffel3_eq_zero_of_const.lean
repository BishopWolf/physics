import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant slice metric has vanishing Christoffel symbols. -/
theorem solution (H : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3) (x : Coords3) :
    christoffel3 (fun _ => H) a b c x = 0 := by
  simp [christoffel3, pd3]
