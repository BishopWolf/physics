/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

/-
The formal statement of the platform theorem `WeakCosmicCensorship.pd3_christoffel_deriv_pair`, mirrored verbatim from the platform as
published (theorem id `73a8592a-e91c-53a8-bcc4-be9ef914128e`).  The preamble is the one the platform stores with it, so the file
reproduces the target exactly as the verifier sees it.
-/

import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem pd3_christoffel_deriv_pair (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (c d : Fin 3) (A B C D : Fin 4)
    (hι : DifferentiableAt ℝ ι x)
    (hΓC : DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (hΓD : DifferentiableAt ℝ (christoffel g A B D) (ι x)) :
    pd3 c (fun y => christoffel g A B D (ι y)) x
        - pd3 d (fun y => christoffel g A B C (ι y)) x
      = (∑ F : Fin 4, pd F (christoffel g A B D) (ι x) * jac34 ι x F c)
        - ∑ F : Fin 4, pd F (christoffel g A B C) (ι x) * jac34 ι x F d := by
  sorry

end WeakCosmicCensorship

