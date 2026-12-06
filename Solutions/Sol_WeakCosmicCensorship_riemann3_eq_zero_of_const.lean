import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant slice metric is flat: the Riemann tensor vanishes. -/
theorem solution (H : Matrix (Fin 3) (Fin 3) ℝ) (a b c d : Fin 3) (x : Coords3) :
    riemann3 (fun _ => H) a b c d x = 0 := by
  have hzero : ∀ i j k : Fin 3,
      christoffel3 (fun _ : Coords3 => H) i j k = fun _ => 0 := by
    intro i j k
    funext y
    simp [christoffel3, pd3]
  simp [riemann3, hzero, pd3]
