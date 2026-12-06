import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The Jacobian of a linear embedding is the embedding itself. -/
theorem solution (M : Coords3 →L[ℝ] Coords) (x : Coords3) (A : Fin 4) (a : Fin 3) :
    jac34 (⇑M) x A a = M (dir3 a) A := by
  have hjac : ∀ (A : Fin 4) (c : Fin 3), jac34 (⇑M) x A c = M (dir3 c) A := by
    intro A c
    have hM : fderiv ℝ (⇑M) x = M := (ContinuousLinearMap.hasFDerivAt M).fderiv
    simp only [jac34, pd3, Matrix.of_apply]
    rw [fderiv_apply (M.differentiableAt) A, hM]
    rfl
  exact hjac A a
