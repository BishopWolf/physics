import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open scoped Matrix
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The covariant derivative of the Jacobian along the slice: the slice derivative of the
Jacobian plus the ambient Christoffel correction. -/
noncomputable def connD (g : MetricField) (ι : Coords3 → Coords) (c a : Fin 3) (A : Fin 4)
    (x : Coords3) : ℝ :=
  pd3 c (fun y => jac34 ι y A a) x
    + ∑ C : Fin 4, ∑ D : Fin 4, christoffel g A C D (ι x) * jac34 ι x C c * jac34 ι x D a

/-- The covariant derivative of the Jacobian along the slice, as a `4 × 3` matrix. -/
noncomputable def connDMat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun A a => connD g ι c a A x

end WeakCosmicCensorship
