import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- Along a linear embedding the induced metric is the ambient metric pulled back by the embedding. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (M : Coords3 →L[ℝ] Coords)
    (x : Coords3) (a b : Fin 3) :
    inducedMetric (fun _ => G) (⇑M) x a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * M (dir3 a) A * M (dir3 b) B := by
  have hjac : ∀ (A : Fin 4) (c : Fin 3), jac34 (⇑M) x A c = M (dir3 c) A := by
    intro A c
    have hM : fderiv ℝ (⇑M) x = M := (ContinuousLinearMap.hasFDerivAt M).fderiv
    simp only [jac34, pd3, Matrix.of_apply]
    rw [fderiv_apply (M.differentiableAt) A, hM]
    rfl
  simp only [inducedMetric, Matrix.of_apply, hjac]
