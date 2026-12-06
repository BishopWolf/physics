import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The Jacobian of an affine embedding is the linear part applied to the coordinate direction. -/
theorem jac34_linear (M : Coords3 →L[ℝ] Coords) (x : Coords3) (A : Fin 4) (a : Fin 3) :
    jac34 (⇑M) x A a = M (dir3 a) A := by
  sorry
end WeakCosmicCensorship
