/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil

The formal statement of the platform theorem `GeneralRelativity.adaptedRiemann_spatial`;
the proof is `Solutions/Sol_Adapted_adaptedRiemann_spatial.lean`.
-/

import Mathlib
import Definitions.Def_AdaptedSlicing

theorem GeneralRelativity.adaptedRiemann_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (a b k l : Fin 3) :
    adaptedRiemann (adaptedMetric h) ginv x
        (Fin.succ a) (Fin.succ b) (Fin.succ k) (Fin.succ l)
      = spatialRiemann h hinv x a b k l
        + extrinsicCurvatureMixed h ginv hinv x a k * extrinsicCurvature h ginv x b l
        - extrinsicCurvatureMixed h ginv hinv x a l * extrinsicCurvature h ginv x b k := by sorry
