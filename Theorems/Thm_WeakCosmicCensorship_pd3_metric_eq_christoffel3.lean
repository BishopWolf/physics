import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The derivative of the spatial metric is the symmetrised Christoffel contraction. -/
theorem pd3_metric_eq_christoffel3 (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c : Fin 3) :
    pd3 a (fun z => h z b c) x
      = ∑ e : Fin 3, christoffel3 h e a b x * h x e c
        + ∑ e : Fin 3, christoffel3 h e a c x * h x b e := by
  sorry

end WeakCosmicCensorship
