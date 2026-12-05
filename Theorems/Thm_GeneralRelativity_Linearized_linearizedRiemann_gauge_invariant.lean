/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil

The formal statement of the platform theorem `GeneralRelativity.Linearized.linearizedRiemann_gauge_invariant`;
the proof is `Solutions/Sol_Linearized_linearizedRiemann_gauge_invariant.lean`.
-/

import Mathlib
import Definitions.Def_LinearizedPerturbation
open GeneralRelativity.Linearized

theorem GeneralRelativity.Linearized.linearizedRiemann_gauge_invariant (P : MetricPerturbation)
    (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (hξ : ∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) x) (r s m n : Fin 4) :
    linearizedRiemann (gaugeTransform P ξ) x r s m n = linearizedRiemann P x r s m n := by sorry
