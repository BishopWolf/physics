import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem riemann_bianchi (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g)
    (a b c d : Fin 4) (x : Coords) (hx : x ∈ U) :
    riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by sorry
end WeakCosmicCensorship
