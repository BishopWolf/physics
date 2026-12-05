/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil

The formal statement of the platform theorem `GeneralRelativity.Linearized.ttWave_linearizedEinstein_zero`;
the proof is `Solutions/Sol_Linearized_ttWave_linearizedEinstein_zero.lean`.
-/

import Mathlib
import Definitions.Def_LinearizedPerturbation
open GeneralRelativity.Linearized

theorem GeneralRelativity.Linearized.ttWave_linearizedEinstein_zero (hPlus hCross : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Fin 4 → ℝ) (i j : Fin 4) :
    linearizedEinstein (ttWave hPlus hCross f) x i j = 0 := by sorry
