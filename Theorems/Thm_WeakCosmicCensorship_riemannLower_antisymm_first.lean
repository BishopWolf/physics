-- DEPRECATED.  The statement below assumes symmetry of the metric at the point only, so the chart
-- Christoffel symbol is not symmetric in its lower indices and the identity fails; the numerical
-- counterexample is `scripts/checks/check_riemannLower_antisymm_first.py`.  The target (`5c5c7315`)
-- is deprecated on the platform.  The corrected statement, which also takes differentiability of
-- the symbol at the point, is `Thm_WeakCosmicCensorship_riemannLower_antisymm_first_c2.lean`.
import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The chart Riemann tensor, lowered with the metric, is antisymmetric in its first pair. -/
theorem riemannLower_antisymm_first (g : MetricField) (x : Coords)
    (hsm : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a)
    (hinv : IsUnit (g x).det) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 := by
  sorry

end WeakCosmicCensorship
