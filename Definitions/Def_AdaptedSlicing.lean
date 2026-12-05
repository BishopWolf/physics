/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib

@[expose] public section

namespace GeneralRelativity

noncomputable def adaptedMetricAt (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  Fin.cases (Fin.cases (-1) (fun _ => 0) ν) (fun i => Fin.cases 0 (fun j => h p i j) ν) μ

noncomputable def adaptedMetric (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  fun p => adaptedMetricAt h p

def IsSpatialInverse (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ∑ m, hinv y i m * h y m j = if i = j then 1 else 0

noncomputable def withCoord (x : Fin 4 → ℝ) (i : Fin 4) (s : ℝ) : Fin 4 → ℝ :=
  fun k => if k = i then s else x k

noncomputable def chartDeriv (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s => f (withCoord x i s)) (x i)

noncomputable def adaptedChristoffel (g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (k i j : Fin 4) : ℝ :=
  (1 / 2) * ∑ l, ginv x k l *
    (chartDeriv i (fun y => g y j l) x + chartDeriv j (fun y => g y i l) x
      - chartDeriv l (fun y => g y i j) x)

/-!

## B. The time components of the connection

-/

noncomputable def extrinsicCurvature (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  -adaptedChristoffel (adaptedMetric h) ginv x
    0 (Fin.succ i) (Fin.succ j)

noncomputable def spatialChristoffel (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ m, hinv x k m *
    (chartDeriv (Fin.succ i) (fun y => h y j m) x
      + chartDeriv (Fin.succ j) (fun y => h y i m) x
      - chartDeriv (Fin.succ m) (fun y => h y i j) x)

noncomputable def spatialRiemann (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) (k l μ ν : Fin 3) : ℝ :=
  chartDeriv (Fin.succ μ) (fun y => spatialChristoffel h hinv y k ν l) x
    - chartDeriv (Fin.succ ν) (fun y => spatialChristoffel h hinv y k μ l) x
    + ∑ lam, spatialChristoffel h hinv x k μ lam * spatialChristoffel h hinv x lam ν l
    - ∑ lam, spatialChristoffel h hinv x k ν lam * spatialChristoffel h hinv x lam μ l

noncomputable def spatialRicci (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) (l ν : Fin 3) : ℝ :=
  ∑ k, spatialRiemann h hinv x k l k ν

noncomputable def adaptedRiemann (g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (k l μ ν : Fin 4) : ℝ :=
  chartDeriv μ (fun y => adaptedChristoffel g ginv y k ν l) x
    - chartDeriv ν (fun y => adaptedChristoffel g ginv y k μ l) x
    + ∑ lam, adaptedChristoffel g ginv x k μ lam * adaptedChristoffel g ginv x lam ν l
    - ∑ lam, adaptedChristoffel g ginv x k ν lam * adaptedChristoffel g ginv x lam μ l

noncomputable def extrinsicCurvatureMixed (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (x : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ m, hinv x i m * extrinsicCurvature h ginv x m j

noncomputable def adaptedRicci (g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ k, adaptedRiemann g ginv x k i k j

noncomputable def extrinsicCurvatureTraceDeriv (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dir : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ j, chartDeriv dir (fun y => extrinsicCurvatureMixed h ginv hinv y j j) x

noncomputable def spatialCovDerivK (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (x : Fin 4 → ℝ) (j i k : Fin 3) : ℝ :=
  chartDeriv (Fin.succ j) (fun y => extrinsicCurvature h ginv y i k) x
    - ∑ m, spatialChristoffel h hinv x m j i * extrinsicCurvature h ginv x m k
    - ∑ m, spatialChristoffel h hinv x m j k * extrinsicCurvature h ginv x i m

noncomputable def spatialDivergenceMixedK (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (x : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, (chartDeriv (Fin.succ j) (fun y => extrinsicCurvatureMixed h ginv hinv y j i) x
    + ∑ m, spatialChristoffel h hinv x j j m * extrinsicCurvatureMixed h ginv hinv x m i
    - ∑ m, spatialChristoffel h hinv x m j i * extrinsicCurvatureMixed h ginv hinv x j m)

noncomputable def spatialScalar (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, hinv x i j * spatialRicci h hinv x i j

noncomputable def adaptedScalar (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ginv x μ ν * adaptedRicci (adaptedMetric h) ginv x μ ν

noncomputable def extrinsicCurvatureTraceDerivSpatial
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, hinv x i j * chartDeriv 0 (fun y => extrinsicCurvature h ginv y i j) x

noncomputable def flatFLRWSpatial (a : ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then (a (x 0)) ^ 2 else 0

noncomputable def flatFLRWInv (a : ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then ((a (x 0)) ^ 2)⁻¹ else 0

noncomputable def flatFLRWMetricInv (a : ℝ → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  if μ = ν then (if μ = 0 then -1 else ((a (x 0)) ^ 2)⁻¹) else 0

end GeneralRelativity
