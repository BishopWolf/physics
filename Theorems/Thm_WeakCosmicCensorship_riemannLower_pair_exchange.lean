import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The lowered Riemann tensor is symmetric in its two pairs of indices. -/
theorem riemannLower_pair_exchange (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (hA1 : ∀ a b c d : Fin 4, ∀ x : Coords,
      riemannLower g a b c d x = - riemannLower g b a c d x)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = riemannLower g c d a b x := by
  sorry
end WeakCosmicCensorship
