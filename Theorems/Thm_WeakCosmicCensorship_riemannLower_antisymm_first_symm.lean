-- DEPRECATED.  The statement below assumes symmetry of the metric field only, and no
-- differentiability: where the chart Christoffel symbols are not differentiable at `x`, Lean's
-- `fderiv` is the junk value `0`, and the surviving quadratic part of `riemann` violates the
-- identity (relative size 2, see `scripts/checks/check_riemannLower_antisymm_first_junk.py`).
-- The corrected statement is `Thm_WeakCosmicCensorship_riemannLower_antisymm_first_c2.lean`.
import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The lowered Riemann tensor is antisymmetric in its first pair, for a metric that is symmetric
as a function of the point. -/
theorem riemannLower_antisymm_first_symm (g : MetricField) (x : Coords)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hinv : IsUnit (g x).det) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 :=
  sorry
end WeakCosmicCensorship
