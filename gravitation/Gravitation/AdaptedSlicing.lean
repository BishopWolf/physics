/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!

# The connection of a slicing in adapted coordinates

## i. Overview

A metric is written in adapted coordinates when the coordinate `t` is the parameter
of the slicing, the lapse is one and the shift vanishes: `g_{tt} = -1`, `g_{ti} = 0`
and `g_{ij} = h_{ij}` for a spatial metric `h` that may depend on `t`.  The time
coordinate is then the proper time of the observers normal to the slices, and the
only way the slices curve is through the time derivative of `h`.

This file records the connection of such a metric.  The time components are fixed
by the adapted form: `Γ^t_{tt} = 0`, `Γ^t_{ti} = 0` and `Γ^i_{tt} = 0`, so the
normal congruence is geodesic and the time coordinate is normal; the mixed
component `Γ^t_{ij} = ½ ∂_t h_{ij}` is half the time derivative of the spatial
metric and therefore is minus the extrinsic curvature of the slice,
`K_{ij} = -½ ∂_t h_{ij}`.  These are the first terms of the Gauss–Codazzi
decomposition that the evolution equations of a slicing need.

## ii. Key results

* `adaptedMetric` : the metric of an adapted slicing, with spatial part `h`.
* `adaptedChristoffel` : the Levi-Civita symbols built from that metric and a
  supplied inverse.
* `adaptedChristoffel_0_0_0`, `adaptedChristoffel_0_0_spatial`,
  `adaptedChristoffel_0_spatial_0` : the time components that vanish.
* `adaptedChristoffel_0_spatial_spatial` : `Γ^t_{ij} = ½ ∂_t h_{ij}`.
* `extrinsicCurvature`, `extrinsicCurvature_eq` : `K_{ij} = -½ ∂_t h_{ij}`, the
  extrinsic curvature of the slice read off the connection.
* `spatialChristoffel`, `adaptedChristoffel_spatial` : the spatial components of
  the four-dimensional symbols are the symbols of the spatial metric, which is
  the connection-level content of the Gauss relation.
* `adaptedChristoffel_spatial_0_spatial` : `Γ^k_{tj} = ½ h^{km}∂_t h_{jm}`.
* `spatialRiemann`, `spatialRicci` : the curvature of the spatial metric, from
  which the Gauss relation and the evolution equation for `K` are stated.

## iii. Table of contents

* A. The metric and its symbols
* B. The time components of the connection
* C. The extrinsic curvature of the slice
* D. The intrinsic connection of the slice
* E. The spatial curvature of a slice

## iv. References

The adapted form and the identification `K_{ij} = -½ ∂_t h_{ij}` are in
Gourgoulhon, *3+1 Formalism in General Relativity*, Sections 3 and 4, and in
Wald, *General Relativity*, Section 10.2. [ref: Gourgoulhon2012, Wald1984]
-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The metric and its symbols

-/

/-- The adapted metric as a chart-point function: the time row and column are
`(-1, 0, 0, 0)` and the spatial block is `h`. -/
noncomputable def adaptedMetricAt (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  Fin.cases (Fin.cases (-1) (fun _ => 0) ν) (fun i => Fin.cases 0 (fun j => h p i j) ν) μ

/-- The metric of an adapted slicing as a field on the chart: the lapse is one, the
shift vanishes, and the spatial part is `h`. -/
noncomputable def adaptedMetric (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  fun p => adaptedMetricAt h p

/-- The inverse pairing of the adapted metric: the caller supplies the entries, and
only the time row enters the connection computed here. -/
noncomputable def adaptedPairing (ginv : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ginv μ ν

/-- The chart point with the coordinate `i` set to `s`. -/
noncomputable def withCoord (x : Fin 4 → ℝ) (i : Fin 4) (s : ℝ) : Fin 4 → ℝ :=
  fun k => if k = i then s else x k

/-- The coordinate derivative in the direction `i`, at the chart point `x`. -/
noncomputable def chartDeriv (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s => f (withCoord x i s)) (x i)

/-- The Levi-Civita symbols of a chart metric with the supplied inverse:
`Γ^k_{ij} = ½ g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def adaptedChristoffel (g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (k i j : Fin 4) : ℝ :=
  (1 / 2) * ∑ l, ginv k l *
    (chartDeriv i (fun y => g y j l) x + chartDeriv j (fun y => g y i l) x
      - chartDeriv l (fun y => g y i j) x)

/-!

## B. The time components of the connection

-/

/-- The time-time-time symbol vanishes: `Γ^t_{tt} = 0`. -/
lemma adaptedChristoffel_0_0_0 (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (t x y z : ℝ) :
    adaptedChristoffel (adaptedMetric h) (adaptedPairing ginv) ![t, x, y, z] 0 0 0
      = 0 := by
  simp [adaptedChristoffel, adaptedPairing, chartDeriv, adaptedMetric, adaptedMetricAt]

/-- The time-time symbol with one spatial index vanishes: `Γ^t_{ti} = 0`, given that
the shift vanishes in the inverse metric as well. -/
lemma adaptedChristoffel_0_0_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (h0 : ∀ l : Fin 4, l ≠ 0 → ginv 0 l = 0)
    (t x y z : ℝ) (i : Fin 3) :
    adaptedChristoffel (adaptedMetric h) (adaptedPairing ginv) ![t, x, y, z]
        0 0 (Fin.succ i) = 0 := by
  simp [adaptedChristoffel, adaptedPairing, chartDeriv, adaptedMetric, adaptedMetricAt,
    Fin.sum_univ_four, h0, deriv_const]

/-- The symbol with two time indices and a spatial upper index vanishes:
`Γ^i_{tt} = 0`, so the normal congruence is geodesic. -/
lemma adaptedChristoffel_0_spatial_0 (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (t x y z : ℝ) (i : Fin 3) :
    adaptedChristoffel (adaptedMetric h) (adaptedPairing ginv) ![t, x, y, z]
        (Fin.succ i) 0 0 = 0 := by
  simp [adaptedChristoffel, adaptedPairing, chartDeriv, adaptedMetric, adaptedMetricAt]

/-- The mixed symbol is half the time derivative of the spatial metric:
`Γ^t_{ij} = ½ ∂_t h_{ij}`.  Only the `g^{tt} = -1` term of the contraction survives,
because the shift vanishes. -/
lemma adaptedChristoffel_0_spatial_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (h00 : ginv 0 0 = -1) (h0 : ∀ l : Fin 4, l ≠ 0 → ginv 0 l = 0)
    (t x y z : ℝ) (i j : Fin 3) :
    adaptedChristoffel (adaptedMetric h) (adaptedPairing ginv) ![t, x, y, z]
        0 (Fin.succ i) (Fin.succ j)
      = (1 / 2) * chartDeriv 0 (fun v => h v i j) ![t, x, y, z] := by
  simp only [adaptedChristoffel, adaptedPairing, chartDeriv, adaptedMetric, adaptedMetricAt,
    Fin.sum_univ_four, Fin.cases_zero, Fin.cases_succ]
  have h1 : ginv 0 1 = 0 := h0 1 (by decide)
  have h2 : ginv 0 2 = 0 := h0 2 (by decide)
  have h3 : ginv 0 3 = 0 := h0 3 (by decide)
  rw [h00, h1, h2, h3]
  simp [deriv_const]

/-!

## C. The extrinsic curvature of the slice

-/

/-- The extrinsic curvature of the slice, read off the connection:
`K_{ij} = -Γ^t_{ij}`, which is `-½ ∂_t h_{ij}` in adapted coordinates. -/
noncomputable def extrinsicCurvature (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (t x y z : ℝ) (i j : Fin 3) : ℝ :=
  -adaptedChristoffel (adaptedMetric h) (adaptedPairing ginv) ![t, x, y, z]
    0 (Fin.succ i) (Fin.succ j)

/-- In adapted coordinates the extrinsic curvature is minus half the time derivative
of the spatial metric: `K_{ij} = -½ ∂_t h_{ij}`. -/
lemma extrinsicCurvature_eq (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (h00 : ginv 0 0 = -1) (h0 : ∀ l : Fin 4, l ≠ 0 → ginv 0 l = 0)
    (t x y z : ℝ) (i j : Fin 3) :
    extrinsicCurvature h ginv t x y z i j
      = -(1 / 2) * chartDeriv 0 (fun v => h v i j) ![t, x, y, z] := by
  rw [extrinsicCurvature, adaptedChristoffel_0_spatial_spatial h ginv h00 h0]
  ring
/-!

## D. The intrinsic connection of the slice

-/

/-- The Christoffel symbols of the spatial metric alone:
`³Γ^k_{ij} = ½ h^{km}(∂_i h_{jm} + ∂_j h_{im} - ∂_m h_{ij})`. -/
noncomputable def spatialChristoffel (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ m, hinv k m *
    (chartDeriv (Fin.succ i) (fun y => h y j m) x
      + chartDeriv (Fin.succ j) (fun y => h y i m) x
      - chartDeriv (Fin.succ m) (fun y => h y i j) x)

/-- The spatial components of the four-dimensional symbols are the symbols of the
spatial metric: `Γ^k_{ij} = ³Γ^k_{ij}` for spatial indices.  This is the
connection-level part of the Gauss relation; the curvature itself follows once
the spatial Riemann tensor is built from these symbols. -/
lemma adaptedChristoffel_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (hinv : Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ l : Fin 4, ginv l 0 = 0)
    (hblk : ∀ i j : Fin 3, ginv (Fin.succ i) (Fin.succ j) = hinv i j)
    (x : Fin 4 → ℝ) (k i j : Fin 3) :
    adaptedChristoffel (adaptedMetric h) (adaptedPairing ginv) x
        (Fin.succ k) (Fin.succ i) (Fin.succ j)
      = spatialChristoffel h hinv x k i j := by
  simp only [adaptedChristoffel, adaptedPairing, spatialChristoffel, adaptedMetric,
    adaptedMetricAt, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, hcol, hblk]
  simp
/-- The mixed symbol with one time index is half the time derivative of the spatial
metric contracted with the spatial inverse: `Γ^k_{tj} = ½ h^{km} ∂_t h_{jm}`.  This
is minus `K^k_j`, the shift of the connection into the normal direction. -/
lemma adaptedChristoffel_spatial_0_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : Fin 4 → Fin 4 → ℝ) (hinv : Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ l : Fin 4, ginv l 0 = 0)
    (hblk : ∀ i j : Fin 3, ginv (Fin.succ i) (Fin.succ j) = hinv i j)
    (x : Fin 4 → ℝ) (k j : Fin 3) :
    adaptedChristoffel (adaptedMetric h) (adaptedPairing ginv) x (Fin.succ k) 0 (Fin.succ j)
      = (1 / 2) * ∑ m, hinv k m * chartDeriv 0 (fun y => h y j m) x := by
  simp only [adaptedChristoffel, adaptedPairing, adaptedMetric, adaptedMetricAt,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, hcol, hblk]
  simp [chartDeriv, deriv_const]

/-!

### The spatial curvature of a slice

-/

/-- The Riemann tensor of the spatial metric, built from its symbols:
`³R^k_{l μν} = ∂_μ ³Γ^k_{νl} - ∂_ν ³Γ^k_{μl} + ³Γ^k_{μλ}³Γ^λ_{νl}
- ³Γ^k_{νλ}³Γ^λ_{μl}`. -/
noncomputable def spatialRiemann (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) (k l μ ν : Fin 3) : ℝ :=
  chartDeriv (Fin.succ μ) (fun y => spatialChristoffel h hinv y k ν l) x
    - chartDeriv (Fin.succ ν) (fun y => spatialChristoffel h hinv y k μ l) x
    + ∑ lam, spatialChristoffel h hinv x k μ lam * spatialChristoffel h hinv x lam ν l
    - ∑ lam, spatialChristoffel h hinv x k ν lam * spatialChristoffel h hinv x lam μ l

/-- The Ricci tensor of the spatial metric: `³R_{lν} = ³R^k_{l k ν}`. -/
noncomputable def spatialRicci (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) (l ν : Fin 3) : ℝ :=
  ∑ k, spatialRiemann h hinv x k l k ν

/-- The spatial Riemann tensor is antisymmetric in its last two indices. -/
lemma spatialRiemann_antisymm (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) (k l μ ν : Fin 3) :
    spatialRiemann h hinv x k l μ ν = -spatialRiemann h hinv x k l ν μ := by
  simp only [spatialRiemann]
  ring

end GeneralRelativity
