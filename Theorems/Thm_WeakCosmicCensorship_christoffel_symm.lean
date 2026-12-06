import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The four-dimensional Christoffel symbol is symmetric in its lower two indices whenever the
metric is symmetric as a function of the point. -/
theorem christoffel_symm (g : MetricField) (x : Coords)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (k i j : Fin 4) :
    christoffel g k i j x = christoffel g k j i x :=
  sorry
end WeakCosmicCensorship
