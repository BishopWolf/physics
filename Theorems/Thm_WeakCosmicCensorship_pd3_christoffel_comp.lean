/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

/-
The formal statement of the platform theorem `WeakCosmicCensorship.pd3_christoffel_comp`, mirrored verbatim from the platform as
published (theorem id `9e50e67b-78b3-57d4-af2f-a870f60852c8`).  The preamble is the one the platform stores with it, so the file
reproduces the target exactly as the verifier sees it.
-/

import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The chart derivative along the slice of the ambient Christoffel symbol composed with the
embedding is the ambient gradient of that symbol contracted with the Jacobian of the embedding. -/
theorem pd3_christoffel_comp (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (a : Fin 3) (A B E : Fin 4)
    (hι : DifferentiableAt ℝ ι x)
    (hΓ : DifferentiableAt ℝ (christoffel g A B E) (ι x)) :
    pd3 a (fun y => christoffel g A B E (ι y)) x
      = ∑ F : Fin 4, pd F (christoffel g A B E) (ι x) * jac34 ι x F a := by
  sorry

end WeakCosmicCensorship

