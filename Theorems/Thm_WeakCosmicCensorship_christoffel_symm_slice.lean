import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The chart Christoffel symbol of a spacetime is symmetric in its lower pair at every point
of the spacetime region. -/
theorem christoffel_symm_slice {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    christoffel g a b c x = christoffel g a c b x := by
  sorry

end WeakCosmicCensorship
