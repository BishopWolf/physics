import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant spacetime metric is flat: the Riemann tensor vanishes. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) (x : Coords) :
    riemann (fun _ => G) a b c d x = 0 := by
  have hzero : ∀ i j k : Fin 4, christoffel (fun _ : Coords => G) i j k = fun _ => 0 := by
    intro i j k
    funext y
    simp [christoffel, pd]
  simp [riemann, hzero, pd]
