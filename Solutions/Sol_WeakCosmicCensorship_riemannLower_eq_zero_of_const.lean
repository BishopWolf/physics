import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant spacetime metric is flat: the lowered Riemann tensor vanishes. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) (x : Coords) :
    riemannLower (fun _ => G) a b c d x = 0 := by
  have hR : ∀ e b c d : Fin 4, riemann (fun _ : Coords => G) e b c d = fun _ => 0 := by
    intro e b c d
    funext y
    have hzero : ∀ i j k : Fin 4, christoffel (fun _ : Coords => G) i j k = fun _ => 0 := by
      intro i j k
      funext z
      simp [christoffel, pd]
    simp [riemann, hzero, pd]
  simp [riemannLower, hR]
