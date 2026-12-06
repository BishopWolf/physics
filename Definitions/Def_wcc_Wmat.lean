import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set Filter Topology StrongCosmicCensorship
open scoped Matrix

namespace WeakCosmicCensorship

/-- The covariant-derivative connection matrix of the slice: in row `F`, column `A`, the ambient
Christoffel symbol `Γ^F{}_{EA}` contracted with the `c`-th Jacobian column. -/
noncomputable def Wmat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun F A => ∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c

end WeakCosmicCensorship
