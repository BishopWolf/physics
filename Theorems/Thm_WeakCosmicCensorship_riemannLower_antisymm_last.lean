import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- Lowering the first index preserves antisymmetry in the last pair. -/
theorem riemannLower_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = - riemannLower g a b d c x := by
  sorry

end WeakCosmicCensorship
