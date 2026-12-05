/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil

The formal statement of the platform theorem `GeneralRelativity.adaptedScalar_eq`;
the proof is `Solutions/Sol_Adapted_adaptedScalar_eq.lean`.
-/

import Mathlib
import Definitions.Def_AdaptedSlicing

theorem GeneralRelativity.adaptedScalar_eq (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) :
    adaptedScalar h ginv x
      = spatialScalar h hinv x
        + (∑ m, extrinsicCurvatureMixed h ginv hinv x m m) ^ 2
        - ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
            * extrinsicCurvatureMixed h ginv hinv x m k
        - extrinsicCurvatureTraceDeriv h ginv hinv 0 x
        - extrinsicCurvatureTraceDerivSpatial h ginv hinv x := by sorry
