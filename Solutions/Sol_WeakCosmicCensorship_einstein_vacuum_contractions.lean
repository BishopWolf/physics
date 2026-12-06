import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- In vacuum, both the normal-normal and the normal-tangential contractions of the Einstein tensor
vanish at a point, for any unit timelike normal. -/
theorem solution (g : MetricField) (x : Coords)
    (hvac : ∀ A B : Fin 4, ricci g A B x = 0) (n : Coords)
    (_hn : gip g x n n = -1) :
    (∑ A : Fin 4, ∑ B : Fin 4,
        (ricci g A B x - (1 / 2) * scalarCurvature g x * g x A B) * n A * n B = 0)
    ∧ (∀ v : Coords, (∑ A : Fin 4, ∑ B : Fin 4, g x A B * n A * v B = 0) →
        ∑ A : Fin 4, ∑ B : Fin 4,
          (ricci g A B x - (1 / 2) * scalarCurvature g x * g x A B) * n A * v B = 0) := by
  have hS : scalarCurvature g x = 0 := by
    simp [scalarCurvature, hvac]
  constructor
  · simp [hS, hvac]
  · intro v _
    simp [hS, hvac]

end WeakCosmicCensorship
