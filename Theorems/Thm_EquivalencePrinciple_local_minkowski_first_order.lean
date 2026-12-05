/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil

The formal statement of the platform theorem `EquivalencePrinciple.local_minkowski_first_order`;
the proof is `Solutions/Sol_EquivalencePrinciple_local_minkowski_first_order.lean`.
-/

import Mathlib
import Definitions.Def_EquivalencePrinciple
open Matrix EquivalencePrinciple

theorem EquivalencePrinciple.local_minkowski_first_order (S : Spacetime) (p : Sp) :
    ∃ φ : Sp → Sp, ContDiff ℝ 2 φ ∧ φ p = 0 ∧
      IsUnit ((Matrix.of fun a i => fderiv ℝ φ p (stdBasis i) a).det) ∧
      (∃ B : Matrix (Fin 4) (Fin 4) ℝ, IsUnit B.det ∧
        Bᵀ * (Matrix.of fun i j => pullbackMetric φ S.g 0 i j) * B
          = Matrix.diagonal minkowskiDiag) ∧
      fderiv ℝ (fun q i j => pullbackMetric φ S.g q i j) 0 = 0 := by sorry
