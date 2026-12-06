import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The tetrad completeness relation: the ambient inverse metric splits into the inverse of the
induced metric on the slice, pulled back with the frame, minus the outer product of the unit normal. -/
theorem metric_completeness (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (x : Coords3)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hinv : IsUnit (g (ι x)).det)
    (hsym : ∀ a b : Fin 4, g (ι x) a b = g (ι x) b a)
    (hunit : gip g (ι x) (n x) (n x) = -1)
    (horth : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (A B : Fin 4) :
    ginv g (ι x) A B
      = (∑ a : Fin 3, ∑ b : Fin 3,
          ginv3 (inducedMetric g ι) x a b * jac34 ι x A a * jac34 ι x B b)
        - n x A * n x B :=
  sorry
end WeakCosmicCensorship
