import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The four-dimensional Christoffel symbol is symmetric in its lower two indices whenever the
metric is symmetric as a function of the point. -/
theorem solution (g : MetricField) (x : Coords)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (k i j : Fin 4) :
    christoffel g k i j x = christoffel g k j i x := by
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : pd i (fun z => g z d j) x = pd i (fun z => g z j d) x := by
    congr 1
    funext z
    exact hsym z d j
  have h2 : pd j (fun z => g z i d) x = pd j (fun z => g z d i) x := by
    congr 1
    funext z
    exact hsym z i d
  have h3 : pd d (fun z => g z i j) x = pd d (fun z => g z j i) x := by
    congr 1
    funext z
    exact hsym z i j
  rw [h1, h2, h3]
  ring
