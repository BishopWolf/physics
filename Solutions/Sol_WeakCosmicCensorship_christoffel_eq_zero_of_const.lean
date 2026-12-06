import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant spacetime metric has vanishing Christoffel symbols. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (x : Coords) :
    christoffel (fun _ => G) a b c x = 0 := by
  simp [christoffel, pd]
