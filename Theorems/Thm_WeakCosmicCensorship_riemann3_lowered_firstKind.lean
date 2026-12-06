/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

/-
The formal statement of the platform theorem `WeakCosmicCensorship.riemann3_lowered_firstKind`, mirrored verbatim from the platform as
published (theorem id `49b0fab1-eaf9-5b40-a569-c3b25d12bfd0`).  The preamble is the one the platform stores with it, so the file
reproduces the target exactly as the verifier sees it.
-/

import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem riemann3_lowered_firstKind (h : Field3) (x : Coords3)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * riemann3 h e b c d x
      = ∑ e : Fin 3,
          h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + ∑ e : Fin 3, (∑ f : Fin 3, christoffel3 h f e c x * h x f a)
            * christoffel3 h e b d x
        - ∑ e : Fin 3, (∑ f : Fin 3, christoffel3 h f e d x * h x f a)
            * christoffel3 h e b c x := by
  sorry

end WeakCosmicCensorship

