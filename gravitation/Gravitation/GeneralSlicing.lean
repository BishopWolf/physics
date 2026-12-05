/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.AdaptedSlicing
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!

# The metric of a general slicing and its inverse

## i. Overview

A chart is adapted to a slicing when its time coordinate is the parameter of the
slices, but the lapse need not be one and the shift need not vanish.  In such a
chart the metric is `g_{tt} = -N² + β_iβ^i`, `g_{ti} = β_i` and `g_{ij} = h_{ij}`,
where `N` is the lapse, `β` the shift and `h` the induced metric on the slices;
the index of the shift is raised with the inverse `h^{ij}` of `h`.

This file records that metric and its inverse, `g^{tt} = -1/N²`,
`g^{ti} = β^i/N²` and `g^{ij} = h^{ij} - β^iβ^j/N²`, and proves that the stated
field contracts with the metric to the Kronecker delta.  The metric of an adapted
slicing, with unit lapse and vanishing shift, is the case `N = 1`, `β = 0`; the
connection, the extrinsic curvature and the curvature decomposition of that case
are in `Gravitation.AdaptedSlicing`.  The generalisation of the connection, of
the extrinsic curvature and of the time symbols is in the later sections here,
together with the specialisations back to the adapted case.

The symbols and the extrinsic curvature are proved without a nonvanishing-lapse
hypothesis, since Lean's division is total and both sides carry the lapse in a
denominator; the physical reading of those identities assumes `N ≠ 0`, which is
the hypothesis of the metric's inverse, of the lowering of the normal and of the
unit norm.

## ii. Key results

* `raisedShift` : the shift with its index raised, `β^i = h^{ij}β_j`.
* `slicedMetricAt`, `slicedMetric` : the metric of a slicing with lapse and shift.
* `slicedInvAt`, `slicedInv` : its inverse, `g^{tt} = -1/N²`, `g^{ti} = β^i/N²`,
  `g^{ij} = h^{ij} - β^iβ^j/N²`.
* `sum_raisedShift_mul_h` : `∑_m β^m h_{mj} = β_j`, the raised shift lowered again.
* `slicedMetric_inverse` : the inverse field contracts with the metric to the
  Kronecker delta.
* `slicedMetric_adapted`, `slicedInv_adapted` : the adapted metric and its inverse
  are the case `N = 1`, `β = 0`.
* `slicedChristoffel_0_spatial_spatial_adapted`,
  `slicedChristoffel_spatial_adapted` : in that case the general symbols are the
  adapted ones, `Γ^t_ij = ½ ∂_t h_ij` and `Γ^k_ij = ³Γ^k_ij`.
* `slicedChristoffel_0_spatial_spatial` : the mixed symbol
  `Γ^t_ij = (2N²)⁻¹(∂_t h_ij - ∂_iβ_j - ∂_jβ_i
  + β^m(∂_i h_jm + ∂_j h_im - ∂_m h_ij))`.
* `slicedExtrinsicCurvature`, `slicedExtrinsicCurvature_eq` : the extrinsic
  curvature `K_ij = -(2N)⁻¹(∂_t h_ij - (𝓛_β h)_ij)` written with chart
  derivatives, and `K_ij = -N Γ^t_ij`.
* `slicedChristoffel_spatial` : the spatial symbols are those of the induced
  metric plus the shift times the extrinsic curvature,
  `Γ^k_ij = ³Γ^k_ij + (β^k/N)K_ij`.
* `slicedExtrinsicCurvature_adapted` : for `N = 1` and vanishing shift it is
  `-½ ∂_t h_ij`, the extrinsic curvature of the adapted slicing.
* `slicedExtrinsicCurvature_comm` : it is symmetric in its two spatial indices
  when the induced metric is.
* `slicedNormalUp`, `slicedNormalDown` : the unit normal of the slices,
  `n^t = 1/N`, `n^i = -β^i/N`, and its covector `n_t = -N`, `n_i = 0`.
* `slicedMetric_mul_normalUp` : the metric lowers `n^μ` to `n_μ`.
* `slicedNormal_unit` : the normal has norm `-1`.
* `chartDeriv_add`, `chartDeriv_sub`, `chartDeriv_mul`, `chartDeriv_div`,
  `chartDeriv_sum` : the chart derivative of a sum, a difference, a pointwise product,
  a pointwise quotient and a finite sum.
* `shiftNormSq`, `chartDeriv_shiftNormSq` : the squared shift `β² = β_jβ^j` and its
  chart derivative, the one the time symbols of a general slicing need.
* `chartDeriv_slicedMetric_00` : `∂_μ g_tt = -2N ∂_μ N + ∂_μ(β²)`.
* `slicedChristoffel_0_0_spatial` : the time-space symbol
  `Γ^t_ti = (2N²)⁻¹(2N ∂_i N - ∂_i(β²) + β^m(∂_t h_im + ∂_iβ_m - ∂_mβ_i))`.
* `slicedChristoffel_0_0_0` : the time-time-time symbol
  `Γ^t_tt = (2N²)⁻¹(2N ∂_t N - ∂_t(β²) + β^m(2∂_tβ_m + 2N ∂_m N - ∂_m(β²)))`.
* `slicedChristoffel_spatial_0_spatial` : the mixed time symbol
  `Γ^k_ti = (2N²)⁻¹β^k(-2N ∂_i N + ∂_i(β²))
  + ½(h^{km} - β^kβ^m/N²)(∂_t h_im + ∂_iβ_m - ∂_mβ_i)`.
* `slicedChristoffel_spatial_0_0` : the spatial time symbol
  `Γ^k_tt = (2N²)⁻¹β^k(-2N ∂_t N + ∂_t(β²))
  + ½(h^{km} - β^kβ^m/N²)(2∂_tβ_m + 2N ∂_m N - ∂_m(β²))`, which together with
  `slicedChristoffel_0_0_0`, `slicedChristoffel_0_0_spatial` and
  `slicedChristoffel_spatial` gives every symbol of the general gauge.
* `slicedChristoffel_0_0_0_adapted`, `slicedChristoffel_0_0_spatial_adapted`,
  `slicedChristoffel_spatial_0_0_adapted` : for unit lapse and vanishing shift
  the time symbols `Γ^t_tt`, `Γ^t_ti` and `Γ^k_tt` vanish, as they do for the
  adapted slicing.
* `slicedChristoffel_spatial_0_spatial_adapted` : in that case
  `Γ^k_ti = ½ h^{km}∂_t h_im`, the mixed time symbol of the adapted slicing.
* `sum_slicedMetric_mul_slicedChristoffel_spatial` : the spatial block of the lowered
  symbol of a general slicing is the symbol of the induced metric,
  `∑_μ g_{aμ}Γ^μ_{lb} = ∑_m h_{am}³Γ^m_{lb}`; the shift cancels because
  `∑_m h_{am}β^m = β_a`, so the Gauss relation carries no lapse or shift terms
  although the mixed symbols do.
* `slicedRiemannLower` : the Riemann tensor of a slicing with its upper index
  lowered by the metric, `⁴R_{abcd} = ∑_μ g_{aμ}⁴R^μ{}_{bcd}`, the component the
  Gauss relation constrains: the mixed component is raised with
  `g^{am} = h^{am} - β^aβ^m/N²`, so the shift can be read off it.
* `slicedRiemannLower_antisymm` : antisymmetry in the last two indices.
* `slicedRiemannLower_adapted` : for unit lapse and vanishing shift it is the
  lowered Riemann tensor of the adapted metric.
* `slicedMetric_symm`, `slicedChristoffel_symm_lower` : the metric of a slicing and
  its symbols are symmetric in their two lower indices when the induced metric is.
* `slicedExtrinsicCurvatureMixed` : the extrinsic curvature of a slicing with its
  first index raised, `K^k{}_i = ∑_m h^{km}K_mi`.
* `sum_h_mul_extrinsicCurvatureMixed`, `sum_h_mul_slicedExtrinsicCurvatureMixed` :
  the induced metric contracts the raised extrinsic curvature back,
  `∑_m h_{am}K^m{}_c = K_{ac}`.
* `slicedRiemannLower_spatial_adapted` : the Gauss relation in lowered form for unit
  lapse and vanishing shift, `⁴R_{abcd} = ³R_{abcd} + K_{ac}K_{bd} - K_{ad}K_{bc}`.
* `slicedRiemann_spatial_lapse`, `slicedRiemannLower_spatial_lapse` : the same for a
  general lapse and vanishing shift, `⁴R^m{}_{bcd} = ³R^m{}_{bcd} + K^m{}_cK_{bd}
  - K^m{}_dK_{bc}` and `⁴R_{abcd} = ³R_{abcd} + K_{ac}K_{bd} - K_{ad}K_{bc}`: the lapse
  enters only through `K` and the induced metric.
* `slicedChristoffel_0_0_0_lapse`, `slicedChristoffel_0_0_spatial_lapse` : with vanishing
  shift the remaining time symbols are logarithmic derivatives of the lapse,
  `Γ^t{}_{tt} = ∂_tN/N` and `Γ^t{}_{ti} = ∂_iN/N`.
* `slicedChristoffel_symm` : the symbols of a slicing are symmetric in their two lower
  indices.
* `slicedChristoffel_spatial_0_0_lapse` : with vanishing shift the time-time symbol with a
  spatial upper index is the raised gradient of the lapse, `Γ^k{}_{tt} = N h^{km}∂_mN`.
* `slicedRiemann_0_0_0_0` : the purely temporal component of the Riemann tensor of a
  slicing vanishes.
* `slicedRicci` : the Ricci tensor of a slicing, `⁴R_ij = ∑_k ⁴R^k{}_{ikj}`.
* `slicedExtrinsicCurvature_contract_swap` : the two contractions of the extrinsic
  curvature with its mixed form coincide, `∑_m K^m{}_jK_{im} = ∑_m K_{jm}K^m{}_i`.
* `slicedRiemann_spatial_0_spatial_0_lapse` : the component `⁴R^m{}_{tmt}`, which carries
  the Laplacian of the lapse, `∂_m(N h^{mk}∂_kN)`, the time derivative of the mixed
  curvature and the gradient and quadratic terms.
* `slicedRicci_0_0_lapse` : the time-time component of the Ricci tensor with a general
  lapse, summed over the spatial index.
* `slicedRicci_spatial_lapse` : the spatial components of the Ricci tensor with a general
  lapse, `⁴R_ij = ³R_ij - ∂_t(K_{ji}/N) - ∂_j(∂_iN/N) + (∂_tN/N)(-K_{ji}/N)
  + (∂_mN/N)³Γ^m{}_{ji} - (∂_jN/N)(∂_iN/N) + K K_ij - 2K_{jm}K^m{}_i`.
* `slicedRiemann_0_spatial_0_spatial_lapse` : the mixed component of the four-dimensional
  Riemann tensor with a general lapse, `⁴R^t{}_{itj} = -∂_t(K_{ji}/N) - ∂_j(∂_iN/N)
  + (∂_tN/N)(-K_{ji}/N) + (∂_mN/N)³Γ^m{}_{ji} - (∂_jN/N)(∂_iN/N) - K_{jm}K^m{}_i`, where
the lapse enters through its second logarithmic derivatives.
* `sum_slicedRiemann_spatial_lapse` : the spatial part of the contraction of the Gauss
  relation, `∑_a ⁴R^a{}_{iaj} = ³R_ij + K K_ij - K^m{}_j K_{im}`, the remaining piece
  of `⁴R_ij` being the mixed component `⁴R^0{}_{i0j}`.
* `chartDeriv_slicedChristoffel_0_spatial_spatial`,
  `chartDeriv_slicedChristoffel_spatial_spatial` : the chart derivatives of the mixed
  symbols, as the derivatives of `-K_ij/N` and of `³Γ^k_ij + (β^k/N)K_ij`; these are
  the `∂K` terms that cancel when the Gauss relation is lowered.
* `slicedChristoffel_0_spatial_spatial_lapse`,
  `slicedChristoffel_spatial_0_spatial_lapse` : with a general lapse and vanishing
  shift the two mixed symbols are `Γ^t_ij = -K_ij/N` and `Γ^k_ti = -N K^k{}_i`, the
  values whose product gives the quadratic terms of the Gauss relation.
* `slicedChristoffel_spatial_0_spatial_lapse_value` : with vanishing shift
  `Γ^k_ti = ½ ∑_m h^{km}∂_t h_im`, the time derivative of the induced metric.

## iii. Table of contents

* A. The metric of a slicing
* B. Its inverse
* C. The adapted metric as a special case
* D. The mixed symbol and the extrinsic curvature
* E. The unit normal of the slices
* F. Chart derivatives and the derivative of the squared shift
* G. The time symbols
* H. The lowered connection of a slice
* I. The Riemann tensor of a slice

## iv. References

The lapse and shift form of the metric is in Gourgoulhon, *3+1 Formalism in
General Relativity*, Section 3.2, and in Wald, *General Relativity*, Section 10.2.
[ref: Gourgoulhon2012, Wald1984]
-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The metric of a slicing

-/

/-- The shift with its index raised by the spatial inverse: `β^i = ∑_j h^{ij}β_j`. -/
noncomputable def raisedShift (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, hinv p i j * β p j

/-- The metric of a slicing with lapse `N`, shift `β` and induced metric `h`, at the
chart point `p`: `g_{tt} = -N² + β_iβ^i`, `g_{ti} = β_i` and `g_{ij} = h_{ij}`,
the shift being raised with `hinv`. -/
noncomputable def slicedMetricAt (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  Fin.cases
    (Fin.cases (-(N p * N p) + ∑ i, β p i * raisedShift hinv β p i) (fun j => β p j) ν)
    (fun i => Fin.cases (β p i) (fun j => h p i j) ν) μ

/-- The metric of a slicing as a field on the chart. -/
noncomputable def slicedMetric (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  fun p => slicedMetricAt N β h hinv p

/-- The metric of a slicing is symmetric when the induced metric is. -/
lemma slicedMetric_symm (N : (Fin 4 → ℝ) → ℝ) (β : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (y : Fin 4 → ℝ) (μ ν : Fin 4) :
    slicedMetric N β h hinv y μ ν = slicedMetric N β h hinv y ν μ := by
  rcases μ.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
  · rcases ν.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
    · simp [slicedMetric, slicedMetricAt]
    · simp [slicedMetric, slicedMetricAt]
  · rcases ν.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
    · simp [slicedMetric, slicedMetricAt]
    · simp only [slicedMetric, slicedMetricAt, Fin.cases_succ]
      exact hsymm y i j

/-- The inverse of the metric of a slicing: `g^{tt} = -1/N²`, `g^{ti} = β^i/N²`
and `g^{ij} = h^{ij} - β^iβ^j/N²`, at the chart point `p`. -/
noncomputable def slicedInvAt (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  Fin.cases
    (Fin.cases (-1 / (N p * N p)) (fun j => raisedShift hinv β p j / (N p * N p)) ν)
    (fun i => Fin.cases (raisedShift hinv β p i / (N p * N p))
      (fun j => hinv p i j
        - raisedShift hinv β p i * raisedShift hinv β p j / (N p * N p)) ν) μ

/-- The inverse of the metric of a slicing as a field on the chart. -/
noncomputable def slicedInv (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  fun p => slicedInvAt N β hinv p

/-!

## B. Its inverse

-/

/-- The raised shift contracted with the spatial metric gives back the shift,
`∑_m β^m h_{mj} = β_j`, once `hinv` is symmetric and inverse to `h`. -/
lemma sum_raisedShift_mul_h (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (p : Fin 4 → ℝ) (j : Fin 3) :
    ∑ m, raisedShift hinv β p m * h p m j = β p j := by
  simp only [raisedShift, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hk : ∀ k : Fin 3,
      ∑ m, hinv p m k * β p k * h p m j = β p k * (∑ m, hinv p k m * h p m j) := by
    intro k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by rw [hinvsymm p m k]; ring)
  simp only [hk, hinv_inv p]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hne
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The stated inverse field contracts with the metric of a slicing to the Kronecker
delta: `∑_ν g^{μν}g_{νρ} = δ^μ_ρ` for a nonvanishing lapse. -/
lemma slicedMetric_inverse (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (p : Fin 4 → ℝ) (μ ρ : Fin 4) :
    ∑ ν, slicedInvAt N β hinv p μ ν * slicedMetricAt N β h hinv p ν ρ
      = if μ = ρ then 1 else 0 := by
  have hN2 : N p * N p ≠ 0 := mul_ne_zero (hN p) (hN p)
  have hsq : N p ^ 2 * (N p)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (hN p), one_pow]
  -- a sum whose summands share the divisor `N²`
  have hsumdiv : ∀ f : Fin 3 → ℝ,
      ∑ m, f m / (N p * N p) = (∑ m, f m) / (N p * N p) := by
    intro f
    simp only [div_eq_mul_inv, Finset.sum_mul]
  -- the two directions of the squared shift
  have hBsq : ∑ m : Fin 3, raisedShift hinv β p m * β p m
      = ∑ i : Fin 3, β p i * raisedShift hinv β p i :=
    Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  revert ρ
  refine Fin.cases ?_ ?_ μ
  · intro ρ
    refine Fin.cases ?_ ?_ ρ
    · conv_lhs => rw [Fin.sum_univ_succ]
      simp only [slicedInvAt, slicedMetricAt, Fin.cases_zero, Fin.cases_succ]
      have hb : ∑ m : Fin 3, raisedShift hinv β p m / (N p * N p) * β p m
          = (∑ m : Fin 3, raisedShift hinv β p m * β p m) / (N p * N p) := by
        rw [← hsumdiv (fun m => raisedShift hinv β p m * β p m)]
        exact Finset.sum_congr rfl (fun m _ => by ring)
      rw [hb, hBsq]
      field_simp
      ring_nf
      simpa using hsq
    · intro j
      conv_lhs => rw [Fin.sum_univ_succ]
      simp only [slicedInvAt, slicedMetricAt, Fin.cases_zero, Fin.cases_succ]
      have hj : ∑ m : Fin 3, raisedShift hinv β p m / (N p * N p) * h p m j
          = β p j / (N p * N p) := by
        have hshape : ∑ m : Fin 3, raisedShift hinv β p m / (N p * N p) * h p m j
            = ∑ m : Fin 3, raisedShift hinv β p m * h p m j / (N p * N p) :=
          Finset.sum_congr rfl (fun m _ => by ring)
        rw [hshape, hsumdiv (fun m => raisedShift hinv β p m * h p m j),
          sum_raisedShift_mul_h h hinv β hinvsymm hinv_inv p j]
      rw [hj]
      field_simp
      ring_nf
      simp [show ¬ ((0 : Fin 4) = Fin.succ j) from
        fun h => Fin.succ_ne_zero j h.symm]
  · intro i ρ
    refine Fin.cases ?_ ?_ ρ
    · conv_lhs => rw [Fin.sum_univ_succ]
      simp only [slicedInvAt, slicedMetricAt, Fin.cases_zero, Fin.cases_succ]
      have hb0 : ∑ m : Fin 3,
          (hinv p i m - raisedShift hinv β p i * raisedShift hinv β p m
            / (N p * N p)) * β p m
          = raisedShift hinv β p i
            - raisedShift hinv β p i
              * (∑ m : Fin 3, raisedShift hinv β p m * β p m) / (N p * N p) := by
        rw [Finset.sum_congr rfl (fun m _ => sub_mul _ _ _), Finset.sum_sub_distrib]
        have hrs : ∑ m : Fin 3, hinv p i m * β p m = raisedShift hinv β p i := rfl
        rw [hrs]
        congr 1
        have hshape : ∑ m : Fin 3,
            (raisedShift hinv β p i * raisedShift hinv β p m / (N p * N p)) * β p m
            = ∑ m : Fin 3, raisedShift hinv β p i
                * (raisedShift hinv β p m * β p m / (N p * N p)) :=
          Finset.sum_congr rfl (fun m _ => by ring)
        rw [hshape, ← Finset.mul_sum,
          hsumdiv (fun m => raisedShift hinv β p m * β p m)]
        ring
      rw [hb0, hBsq]
      field_simp
      ring_nf
      simp [Fin.succ_ne_zero i]
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (hN p)), mul_one, sub_self]
    · intro j
      conv_lhs => rw [Fin.sum_univ_succ]
      simp only [slicedInvAt, slicedMetricAt, Fin.cases_zero, Fin.cases_succ]
      have hbij : ∑ m : Fin 3,
          (hinv p i m - raisedShift hinv β p i * raisedShift hinv β p m
            / (N p * N p)) * h p m j
          = (if i = j then (1 : ℝ) else 0)
            - raisedShift hinv β p i * β p j / (N p * N p) := by
        rw [Finset.sum_congr rfl (fun m _ => sub_mul _ _ _), Finset.sum_sub_distrib,
          hinv_inv p i j]
        congr 1
        have hshape : ∑ m : Fin 3,
            (raisedShift hinv β p i * raisedShift hinv β p m / (N p * N p)) * h p m j
            = ∑ m : Fin 3, raisedShift hinv β p i
                * (raisedShift hinv β p m * h p m j / (N p * N p)) :=
          Finset.sum_congr rfl (fun m _ => by ring)
        rw [hshape, ← Finset.mul_sum,
          hsumdiv (fun m => raisedShift hinv β p m * h p m j),
          sum_raisedShift_mul_h h hinv β hinvsymm hinv_inv p j]
        ring
      rw [hbij]
      field_simp
      ring_nf
      simp [Fin.succ_inj]

/-!

## C. The adapted metric as a special case

-/

/-!

## D. The mixed symbol and the extrinsic curvature

-/

/-- The mixed symbol of a slicing with lapse and shift:
`Γ^t_ij = (2N²)⁻¹(∂_t h_ij - ∂_iβ_j - ∂_jβ_i
+ β^m(∂_i h_jm + ∂_j h_im - ∂_m h_ij))`, the bracket being
`(∂_t - 𝓛_β)h_ij` written out with chart derivatives. -/
lemma slicedChristoffel_0_spatial_spatial (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p
        0 (Fin.succ i) (Fin.succ j)
      = 1 / (2 * (N p * N p)) *
          (chartDeriv 0 (fun y => h y i j) p
            - chartDeriv (Fin.succ i) (fun y => β y j) p
            - chartDeriv (Fin.succ j) (fun y => β y i) p
            + ∑ m, raisedShift hinv β p m *
                (chartDeriv (Fin.succ i) (fun y => h y j m) p
                  + chartDeriv (Fin.succ j) (fun y => h y i m) p
                  - chartDeriv (Fin.succ m) (fun y => h y i j) p)) := by
  simp only [adaptedChristoffel]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, slicedInv, slicedInvAt,
    Fin.cases_zero, Fin.cases_succ]
  field_simp
  have hS : ∑ m : Fin 3, raisedShift hinv β p m
        * (chartDeriv (Fin.succ i) (fun y => h y j m) p
          + chartDeriv (Fin.succ j) (fun y => h y i m) p
          - chartDeriv (Fin.succ m) (fun y => h y i j) p) / N p ^ 2
      = (∑ m : Fin 3, raisedShift hinv β p m
          * (chartDeriv (Fin.succ i) (fun y => h y j m) p
            + chartDeriv (Fin.succ j) (fun y => h y i m) p
            - chartDeriv (Fin.succ m) (fun y => h y i j) p)) / N p ^ 2 := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [hS]
  field_simp
  ring

/-- The extrinsic curvature of a slicing with lapse and shift,
`K_ij = -(2N)⁻¹(∂_t h_ij - (𝓛_β h)_ij)`, the Lie derivative written out with
chart derivatives: `K_ij = -(2N)⁻¹(∂_t h_ij - ∂_iβ_j - ∂_jβ_i
+ β^m(∂_i h_jm + ∂_j h_im - ∂_m h_ij))`. -/
noncomputable def slicedExtrinsicCurvature (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  1 / (2 * N p) *
    (chartDeriv (Fin.succ i) (fun y => β y j) p
      + chartDeriv (Fin.succ j) (fun y => β y i) p
      - chartDeriv 0 (fun y => h y i j) p
      - ∑ m, raisedShift hinv β p m *
          (chartDeriv (Fin.succ i) (fun y => h y j m) p
            + chartDeriv (Fin.succ j) (fun y => h y i m) p
            - chartDeriv (Fin.succ m) (fun y => h y i j) p))

/-- The extrinsic curvature of a slicing is minus the lapse times the mixed
symbol: `K_ij = -N Γ^t_ij`. -/
lemma slicedExtrinsicCurvature_eq (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i j : Fin 3) :
    slicedExtrinsicCurvature N β h hinv p i j
      = -(N p) * adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv)
          p 0 (Fin.succ i) (Fin.succ j) := by
  simp only [slicedExtrinsicCurvature]
  rw [slicedChristoffel_0_spatial_spatial N β h hinv p i j]
  field_simp
  ring

/-- The spatial symbols of a slicing with lapse and shift are those of the induced
metric plus the shift times the extrinsic curvature:
`Γ^k_ij = ³Γ^k_ij + (β^k/N)K_ij`. -/
lemma slicedChristoffel_spatial (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (k i j : Fin 3) :
    adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p
        (Fin.succ k) (Fin.succ i) (Fin.succ j)
      = spatialChristoffel h hinv p k i j
        + raisedShift hinv β p k / N p
          * slicedExtrinsicCurvature N β h hinv p i j := by
  simp only [adaptedChristoffel]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, slicedInv, slicedInvAt, spatialChristoffel,
    slicedExtrinsicCurvature, Fin.cases_zero, Fin.cases_succ]
  set A : Fin 3 → ℝ := fun m =>
    chartDeriv (Fin.succ i) (fun y => h y j m) p
      + chartDeriv (Fin.succ j) (fun y => h y i m) p
      - chartDeriv (Fin.succ m) (fun y => h y i j) p
  simp only [sub_mul, Finset.sum_sub_distrib]
  have hS2 : ∑ m : Fin 3,
      raisedShift hinv β p k * raisedShift hinv β p m / (N p * N p) * A m
      = raisedShift hinv β p k / (N p * N p) * (∑ m : Fin 3, raisedShift hinv β p m * A m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [hS2]
  field_simp
  ring

/-- The extrinsic curvature of a slicing with its first index raised by the spatial
inverse: `K^k{}_i = ∑_m h^{km}K_mi`. -/
noncomputable def slicedExtrinsicCurvatureMixed (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ m, hinv p i m * slicedExtrinsicCurvature N β h hinv p m j

/-- The symbols of a slicing are symmetric in their two lower indices when the
induced metric is: the formula is symmetric in them once `g` is. -/
lemma slicedChristoffel_symm_lower (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (p : Fin 4 → ℝ) (k i j : Fin 4) :
    adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p k i j
      = adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p k j i := by
  simp only [adaptedChristoffel]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have h3 : (fun y => slicedMetric N β h hinv y i j)
      = fun y => slicedMetric N β h hinv y j i := by
    funext y
    exact slicedMetric_symm N β h hinv hsymm y i j
  rw [h3]
  ring

/-- The extrinsic curvature of a slicing is symmetric when the induced metric is:
the bracket `∂_t h_ij - (𝓛_β h)_ij` is symmetric in `i` and `j` for symmetric `h`. -/
lemma slicedExtrinsicCurvature_comm (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (p : Fin 4 → ℝ) (i j : Fin 3) :
    slicedExtrinsicCurvature N β h hinv p i j
      = slicedExtrinsicCurvature N β h hinv p j i := by
  have hderiv : chartDeriv 0 (fun y => h y i j) p
      = chartDeriv 0 (fun y => h y j i) p := by
    simp only [chartDeriv]
    congr 1
    funext s
    exact hsymm _ i j
  have hsum : ∑ m : Fin 3, raisedShift hinv β p m
        * (chartDeriv (Fin.succ i) (fun y => h y j m) p
          + chartDeriv (Fin.succ j) (fun y => h y i m) p
          - chartDeriv (Fin.succ m) (fun y => h y i j) p)
      = ∑ m : Fin 3, raisedShift hinv β p m
        * (chartDeriv (Fin.succ j) (fun y => h y i m) p
          + chartDeriv (Fin.succ i) (fun y => h y j m) p
          - chartDeriv (Fin.succ m) (fun y => h y j i) p) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hm : chartDeriv (Fin.succ m) (fun y => h y i j) p
        = chartDeriv (Fin.succ m) (fun y => h y j i) p := by
      simp only [chartDeriv]
      congr 1
      funext s
      exact hsymm _ i j
    rw [hm]
    ring
  simp only [slicedExtrinsicCurvature]
  rw [hderiv, hsum]
  ring

/-- In the case of unit lapse and vanishing shift the extrinsic curvature of a
slicing is `-½ ∂_t h_ij`, which is the extrinsic curvature of the adapted
slicing. -/
lemma slicedExtrinsicCurvature_adapted (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i j : Fin 3) :
    slicedExtrinsicCurvature (fun _ => 1) (fun _ _ => 0) h hinv p i j
      = -(1 / 2) * chartDeriv 0 (fun y => h y i j) p := by
  simp [slicedExtrinsicCurvature, raisedShift, chartDeriv]

/-- The metric of an adapted slicing is the case of unit lapse and vanishing shift,
so the general definition is not vacuous. -/
lemma slicedMetric_adapted (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    slicedMetric (fun _ => 1) (fun _ _ => 0) h hinv = adaptedMetric h := by
  funext p μ ν
  refine Fin.cases ?_ ?_ μ <;> refine Fin.cases ?_ ?_ ν <;>
    simp [slicedMetric, slicedMetricAt, adaptedMetric, adaptedMetricAt]

/-- In the case of unit lapse and vanishing shift the mixed symbol of the general
slicing is `½ ∂_t h_ij`, which is the mixed symbol of the adapted slicing. -/
lemma slicedChristoffel_0_spatial_spatial_adapted
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedChristoffel (slicedMetric (fun _ => 1) (fun _ _ => 0) h hinv)
        (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p 0 (Fin.succ i) (Fin.succ j)
      = (1 / 2) * chartDeriv 0 (fun y => h y i j) p := by
  rw [slicedChristoffel_0_spatial_spatial]
  simp [raisedShift, chartDeriv]

/-- In the case of unit lapse and vanishing shift the spatial symbols of the general
slicing are those of the induced metric, `Γ^k_ij = ³Γ^k_ij`, which is the spatial
symbol of the adapted slicing. -/
lemma slicedChristoffel_spatial_adapted (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (k i j : Fin 3) :
    adaptedChristoffel (slicedMetric (fun _ => 1) (fun _ _ => 0) h hinv)
        (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p (Fin.succ k) (Fin.succ i) (Fin.succ j)
      = spatialChristoffel h hinv p k i j := by
  rw [slicedChristoffel_spatial]
  simp [raisedShift]

/-- In the case of unit lapse and vanishing shift the inverse of a slicing is the
block `(-1, 0, 0, h^{ij})`, so the general inverse is not vacuous either. -/
lemma slicedInv_adapted (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    slicedInv (fun _ => 1) (fun _ _ => 0) hinv p μ ν
      = Fin.cases (Fin.cases (-1) (fun _ => 0) ν)
          (fun i => Fin.cases 0 (fun j => hinv p i j) ν) μ := by
  refine Fin.cases ?_ ?_ μ <;> refine Fin.cases ?_ ?_ ν <;>
    simp [slicedInv, slicedInvAt, raisedShift]

/-!

## E. The unit normal of the slices

-/

/-- The future-pointing unit normal of the slices, with components
`n^t = 1/N` and `n^i = -β^i/N`. -/
noncomputable def slicedNormalUp (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  Fin.cases (1 / N p) (fun i => -(raisedShift hinv β p i / N p)) μ

/-- The normal covector of the slices, `n_t = -N` and `n_i = 0`: the normal is
aligned with the time coordinate. -/
noncomputable def slicedNormalDown (N : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ)
    (μ : Fin 4) : ℝ :=
  Fin.cases (-N p) (fun _ => 0) μ

/-- The metric lowers the normal vector to the normal covector,
`∑_ν g_{μν}n^ν = n_μ`. -/
lemma slicedMetric_mul_normalUp (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (p : Fin 4 → ℝ) (μ : Fin 4) :
    ∑ ν, slicedMetric N β h hinv p μ ν * slicedNormalUp N β hinv p ν
      = slicedNormalDown N p μ := by
  have hsumdiv : ∀ f : Fin 3 → ℝ, ∑ m, f m / N p = (∑ m, f m) / N p := by
    intro f
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hfac : ∀ a b : Fin 3 → ℝ,
      ∑ m, a m * (-(b m / N p)) = -(∑ m, a m * b m) / N p := by
    intro a b
    have hshape : ∑ m : Fin 3, a m * (-(b m / N p))
        = -(∑ m : Fin 3, a m * b m / N p) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [hshape, hsumdiv (fun m => a m * b m)]
    ring
  refine Fin.cases ?_ ?_ μ
  · conv_lhs => rw [Fin.sum_univ_succ]
    simp only [slicedMetric, slicedMetricAt, slicedNormalUp, slicedNormalDown,
      Fin.cases_zero, Fin.cases_succ]
    rw [hfac (fun m => β p m) (fun m => raisedShift hinv β p m)]
    rw [show ((-(N p * N p) + ∑ i : Fin 3, β p i * raisedShift hinv β p i)
          * (1 / N p) + (-∑ m : Fin 3, β p m * raisedShift hinv β p m) / N p) = -N p from by
      have hmul : ((-(N p * N p) + ∑ i : Fin 3, β p i * raisedShift hinv β p i)
            * (1 / N p) + (-∑ m : Fin 3, β p m * raisedShift hinv β p m) / N p) * N p
            = -N p * N p := by
        field_simp
        ring_nf
        rw [show N p ^ 3 * (N p)⁻¹ = N p ^ 2 from by
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ (hN p), mul_one]]
      exact mul_right_cancel₀ (hN p) hmul]
  · intro j
    conv_lhs => rw [Fin.sum_univ_succ]
    simp only [slicedMetric, slicedMetricAt, slicedNormalUp, slicedNormalDown,
      Fin.cases_zero, Fin.cases_succ]
    rw [hfac (fun m => h p j m) (fun m => raisedShift hinv β p m)]
    have hsym : ∑ m : Fin 3, h p j m * raisedShift hinv β p m
        = ∑ m : Fin 3, raisedShift hinv β p m * h p m j := by
      exact Finset.sum_congr rfl (fun m _ => by rw [hsymm p j m, mul_comm])
    rw [hsym, sum_raisedShift_mul_h h hinv β hinvsymm hinv_inv p j]
    field_simp
    ring

/-- The normal of the slices has norm `-1`: `n^μ n_μ = -1` for a nonvanishing
lapse. -/
lemma slicedNormal_unit (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0) (p : Fin 4 → ℝ) :
    ∑ μ, slicedNormalDown N p μ * slicedNormalUp N β hinv p μ = -1 := by
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedNormalDown, slicedNormalUp, Fin.cases_zero, Fin.cases_succ]
  rw [show ∑ i : Fin 3, (0 : ℝ) * (-(raisedShift hinv β p i / N p)) = 0 from
    Finset.sum_eq_zero (fun i _ => by ring), add_zero]
  rw [show -N p * (1 / N p) = -1 from by
    rw [show -N p * (1 / N p) = -(N p * (1 / N p)) from by ring, mul_one_div,
      div_self (hN p)]]

/-!

## F. Chart derivatives and the derivative of the squared shift

-/

/-- The chart derivative is additive. -/
lemma chartDeriv_add (i : Fin 4) (f g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (withCoord x i s)) (x i))
    (hg : DifferentiableAt ℝ (fun s => g (withCoord x i s)) (x i)) :
    chartDeriv i (fun y => f y + g y) x = chartDeriv i f x + chartDeriv i g x := by
  simp only [chartDeriv]
  exact deriv_add hf hg

/-- The chart derivative is subtractive. -/
lemma chartDeriv_sub (i : Fin 4) (f g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (withCoord x i s)) (x i))
    (hg : DifferentiableAt ℝ (fun s => g (withCoord x i s)) (x i)) :
    chartDeriv i (fun y => f y - g y) x = chartDeriv i f x - chartDeriv i g x := by
  simp only [chartDeriv]
  exact deriv_sub hf hg

/-- The chart derivative of a product is the product rule. -/
lemma chartDeriv_mul (i : Fin 4) (f g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (withCoord x i s)) (x i))
    (hg : DifferentiableAt ℝ (fun s => g (withCoord x i s)) (x i)) :
    chartDeriv i (fun y => f y * g y) x
      = chartDeriv i f x * g x + f x * chartDeriv i g x := by
  simp only [chartDeriv]
  have h := deriv_mul hf hg
  rw [withCoord_self] at h
  exact h

/-- The chart derivative of a quotient is the quotient rule. -/
lemma chartDeriv_div (i : Fin 4) (f g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (withCoord x i s)) (x i))
    (hg : DifferentiableAt ℝ (fun s => g (withCoord x i s)) (x i))
    (hgx : g x ≠ 0) :
    chartDeriv i (fun y => f y / g y) x
      = (chartDeriv i f x * g x - f x * chartDeriv i g x) / (g x) ^ 2 := by
  simp only [chartDeriv]
  have hgx' : g (withCoord x i (x i)) ≠ 0 := by rw [withCoord_self]; exact hgx
  rw [deriv_fun_div hf hg hgx']
  simp [withCoord_self]

/-- The chart derivative of a finite sum is the sum of the chart derivatives. -/
lemma chartDeriv_sum (i : Fin 4) (f : Fin 3 → (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : ∀ m, DifferentiableAt ℝ (fun s => f m (withCoord x i s)) (x i)) :
    chartDeriv i (fun y => ∑ m, f m y) x = ∑ m, chartDeriv i (f m) x := by
  simp only [chartDeriv]
  exact deriv_fun_sum (fun m _ => hf m)

/-- The squared norm of the shift as a function on the chart, `β² = β_jβ^j`. -/
noncomputable def shiftNormSq (β : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  ∑ j, β y j * raisedShift hinv β y j

/-- The chart derivative of the time-time component of the metric of a slicing:
`∂_μ g_tt = -2N ∂_μ N + ∂_μ(β²)`. -/
lemma chartDeriv_slicedMetric_00 (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (i : Fin 4) (x : Fin 4 → ℝ)
    (hN : DifferentiableAt ℝ (fun s => N (withCoord x i s)) (x i))
    (hsh : DifferentiableAt ℝ (fun s => shiftNormSq β hinv (withCoord x i s)) (x i)) :
    chartDeriv i (fun y => slicedMetric N β h hinv y 0 0) x
      = -2 * N x * chartDeriv i N x + chartDeriv i (shiftNormSq β hinv) x := by
  have hfun : (fun y => slicedMetric N β h hinv y 0 0)
      = fun y => -(N y * N y) + shiftNormSq β hinv y := by
    funext y
    simp [slicedMetric, slicedMetricAt, shiftNormSq, Fin.cases_zero]
  rw [hfun,
    chartDeriv_add i (fun y => -(N y * N y)) (shiftNormSq β hinv) x
      ((hN.mul hN).neg) hsh,
    chartDeriv_neg, chartDeriv_mul i N N x hN hN]
  ring

/-- The chart derivative of the squared shift, expanded with the product rule. -/
lemma chartDeriv_shiftNormSq (i : Fin 4) (β : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ)
    (hβ : ∀ j, DifferentiableAt ℝ (fun s => β (withCoord x i s) j) (x i))
    (hh : ∀ j k, DifferentiableAt ℝ (fun s => hinv (withCoord x i s) j k) (x i)) :
    chartDeriv i (shiftNormSq β hinv) x
      = ∑ j, (chartDeriv i (fun y => β y j) x * raisedShift hinv β x j
          + β x j * ∑ k, (chartDeriv i (fun y => hinv y j k) x * β x k
              + hinv x j k * chartDeriv i (fun y => β y k) x)) := by
  have hinnerDiff : ∀ j, DifferentiableAt ℝ
      (fun s => raisedShift hinv β (withCoord x i s) j) (x i) := by
    intro j
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun k (s : ℝ) => hinv (withCoord x i s) j k * β (withCoord x i s) k)
      (fun k _ => DifferentiableAt.mul (hh j k) (hβ k))
    simp only [raisedShift]
    convert h using 1
    ext s
    simp only [Finset.sum_apply]
  have hinner : ∀ j, chartDeriv i (fun y => raisedShift hinv β y j) x
      = ∑ k, (chartDeriv i (fun y => hinv y j k) x * β x k
          + hinv x j k * chartDeriv i (fun y => β y k) x) := by
    intro j
    simp only [raisedShift]
    rw [chartDeriv_sum _ _ _ (fun k => DifferentiableAt.mul (hh j k) (hβ k))]
    exact Finset.sum_congr rfl (fun k _ => by
      rw [chartDeriv_mul i (fun y => hinv y j k) (fun y => β y k) x (hh j k) (hβ k)])
  rw [show shiftNormSq β hinv = fun y => ∑ j, β y j * raisedShift hinv β y j from rfl]
  rw [chartDeriv_sum _ _ _ (fun j => DifferentiableAt.mul (hβ j) (hinnerDiff j))]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [chartDeriv_mul i (fun y => β y j) (fun y => raisedShift hinv β y j) x
      (hβ j) (hinnerDiff j), hinner j])

/-!

## G. The time symbols

-/

/-- The time-space symbols of a slicing with lapse and shift,
`Γ^t_ti = (2N²)⁻¹(2N ∂_i N - ∂_i(β²) + β^m(∂_t h_im + ∂_iβ_m - ∂_mβ_i))`. -/
lemma slicedChristoffel_0_0_spatial (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i : Fin 3)
    (hN : DifferentiableAt ℝ (fun s => N (withCoord p (Fin.succ i) s)) (p (Fin.succ i)))
    (hsh : DifferentiableAt ℝ (fun s => shiftNormSq β hinv (withCoord p (Fin.succ i) s))
      (p (Fin.succ i))) :
    adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p 0 0 (Fin.succ i)
      = 1 / (2 * (N p * N p)) *
          (2 * N p * chartDeriv (Fin.succ i) N p
            - chartDeriv (Fin.succ i) (shiftNormSq β hinv) p
            + ∑ m, raisedShift hinv β p m *
                (chartDeriv 0 (fun y => h y i m) p
                  + chartDeriv (Fin.succ i) (fun y => β y m) p
                  - chartDeriv (Fin.succ m) (fun y => β y i) p)) := by
  simp only [adaptedChristoffel]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, slicedInv, slicedInvAt,
    Fin.cases_zero, Fin.cases_succ]
  have hfold : (fun y => -(N y * N y) + ∑ j, β y j * raisedShift hinv β y j)
      = fun y => slicedMetric N β h hinv y 0 0 := by
    funext y
    simp [slicedMetric, slicedMetricAt, Fin.cases_zero]
  rw [hfold, chartDeriv_slicedMetric_00 N β h hinv (Fin.succ i) p hN hsh]
  field_simp
  have hS : ∑ m : Fin 3, raisedShift hinv β p m
        * (chartDeriv 0 (fun y => h y i m) p
          + chartDeriv (Fin.succ i) (fun y => β y m) p
          - chartDeriv (Fin.succ m) (fun y => β y i) p) / N p ^ 2
      = (∑ m : Fin 3, raisedShift hinv β p m
          * (chartDeriv 0 (fun y => h y i m) p
            + chartDeriv (Fin.succ i) (fun y => β y m) p
            - chartDeriv (Fin.succ m) (fun y => β y i) p)) / N p ^ 2 := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [hS]
  field_simp
  ring

/-- The time-time-time symbol of a slicing with lapse and shift,
`Γ^t_tt = (2N²)⁻¹(2N ∂_t N - ∂_t(β²)
+ β^m(2∂_tβ_m + 2N ∂_m N - ∂_m(β²)))`. -/
lemma slicedChristoffel_0_0_0 (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ)
    (hNt : DifferentiableAt ℝ (fun s => N (withCoord p 0 s)) (p 0))
    (hsh_t : DifferentiableAt ℝ (fun s => shiftNormSq β hinv (withCoord p 0 s)) (p 0))
    (hNm : ∀ m, DifferentiableAt ℝ (fun s => N (withCoord p (Fin.succ m) s))
      (p (Fin.succ m)))
    (hsh_m : ∀ m, DifferentiableAt ℝ
      (fun s => shiftNormSq β hinv (withCoord p (Fin.succ m) s)) (p (Fin.succ m))) :
    adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p 0 0 0
      = 1 / (2 * (N p * N p)) *
          (2 * N p * chartDeriv 0 N p - chartDeriv 0 (shiftNormSq β hinv) p
            + ∑ m, raisedShift hinv β p m *
                (2 * chartDeriv 0 (fun y => β y m) p
                  + 2 * N p * chartDeriv (Fin.succ m) N p
                  - chartDeriv (Fin.succ m) (shiftNormSq β hinv) p)) := by
  simp only [adaptedChristoffel]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, slicedInv, slicedInvAt,
    Fin.cases_zero, Fin.cases_succ]
  have hfold : (fun y => -(N y * N y) + ∑ j, β y j * raisedShift hinv β y j)
      = fun y => slicedMetric N β h hinv y 0 0 := by
    funext y
    simp [slicedMetric, slicedMetricAt, Fin.cases_zero]
  rw [hfold, chartDeriv_slicedMetric_00 N β h hinv 0 p hNt hsh_t]
  have hsum : ∑ m : Fin 3, raisedShift hinv β p m / (N p * N p)
        * (chartDeriv 0 (fun y => β y m) p + chartDeriv 0 (fun y => β y m) p
          - chartDeriv (Fin.succ m) (fun y => slicedMetric N β h hinv y 0 0) p)
      = ∑ m : Fin 3, raisedShift hinv β p m / (N p * N p)
        * (chartDeriv 0 (fun y => β y m) p + chartDeriv 0 (fun y => β y m) p
          + 2 * N p * chartDeriv (Fin.succ m) N p
          - chartDeriv (Fin.succ m) (shiftNormSq β hinv) p) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [chartDeriv_slicedMetric_00 N β h hinv (Fin.succ m) p (hNm m) (hsh_m m)]
    ring
  rw [hsum]
  field_simp
  have hS : ∑ x : Fin 3, raisedShift hinv β p x
        * ((1 + 1) * chartDeriv 0 (fun y => β y x) p
          + 2 * N p * chartDeriv (Fin.succ x) N p
          - chartDeriv (Fin.succ x) (shiftNormSq β hinv) p) / N p ^ 2
      = (∑ x : Fin 3, raisedShift hinv β p x
        * ((1 + 1) * chartDeriv 0 (fun y => β y x) p
          + 2 * N p * chartDeriv (Fin.succ x) N p
          - chartDeriv (Fin.succ x) (shiftNormSq β hinv) p)) / N p ^ 2 := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [hS]
  field_simp
  have hsum2 : ∑ x : Fin 3, raisedShift hinv β p x
        * ((1 + 1) * chartDeriv 0 (fun y => β y x) p
          + 2 * N p * chartDeriv (Fin.succ x) N p
          - chartDeriv (Fin.succ x) (shiftNormSq β hinv) p)
      = ∑ x : Fin 3, raisedShift hinv β p x
        * (2 * (chartDeriv 0 (fun y => β y x) p + N p * chartDeriv (Fin.succ x) N p)
          - chartDeriv (Fin.succ x) (shiftNormSq β hinv) p) := by
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hsum2]
  ring

/-- The mixed time symbol of a slicing with lapse and shift,
`Γ^k_ti = (2N²)⁻¹β^k(-2N ∂_i N + ∂_i(β²))
+ ½(h^{km} - β^kβ^m/N²)(∂_t h_im + ∂_iβ_m - ∂_mβ_i)`. -/
lemma slicedChristoffel_spatial_0_spatial (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (k i : Fin 3)
    (hN : ∀ m, DifferentiableAt ℝ (fun s => N (withCoord p (Fin.succ m) s))
      (p (Fin.succ m)))
    (hsh : ∀ m, DifferentiableAt ℝ
      (fun s => shiftNormSq β hinv (withCoord p (Fin.succ m) s)) (p (Fin.succ m))) :
    adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p
        (Fin.succ k) 0 (Fin.succ i)
      = raisedShift hinv β p k / (2 * (N p * N p))
          * (-2 * N p * chartDeriv (Fin.succ i) N p
              + chartDeriv (Fin.succ i) (shiftNormSq β hinv) p)
        + 1 / 2 * ∑ m,
            (hinv p k m
              - raisedShift hinv β p k * raisedShift hinv β p m / (N p * N p))
            * (chartDeriv 0 (fun y => h y i m) p
                + chartDeriv (Fin.succ i) (fun y => β y m) p
                - chartDeriv (Fin.succ m) (fun y => β y i) p) := by
  simp only [adaptedChristoffel]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, slicedInv, slicedInvAt,
    Fin.cases_zero, Fin.cases_succ]
  have hfold : (fun y => -(N y * N y) + ∑ j, β y j * raisedShift hinv β y j)
      = fun y => slicedMetric N β h hinv y 0 0 := by
    funext y
    simp [slicedMetric, slicedMetricAt, Fin.cases_zero]
  rw [hfold, chartDeriv_slicedMetric_00 N β h hinv (Fin.succ i) p (hN i) (hsh i)]
  field_simp
  ring

/-- The spatial time symbol of a slicing with lapse and shift,
`Γ^k_tt = (2N²)⁻¹β^k(-2N ∂_t N + ∂_t(β²))
+ ½(h^{km} - β^kβ^m/N²)(2∂_tβ_m + 2N ∂_m N - ∂_m(β²))`. -/
lemma slicedChristoffel_spatial_0_0 (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (k : Fin 3)
    (hNt : DifferentiableAt ℝ (fun s => N (withCoord p 0 s)) (p 0))
    (hsh_t : DifferentiableAt ℝ (fun s => shiftNormSq β hinv (withCoord p 0 s)) (p 0))
    (hNm : ∀ m, DifferentiableAt ℝ (fun s => N (withCoord p (Fin.succ m) s))
      (p (Fin.succ m)))
    (hsh_m : ∀ m, DifferentiableAt ℝ
      (fun s => shiftNormSq β hinv (withCoord p (Fin.succ m) s)) (p (Fin.succ m))) :
    adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p
        (Fin.succ k) 0 0
      = raisedShift hinv β p k / (2 * (N p * N p))
          * (-2 * N p * chartDeriv 0 N p
              + chartDeriv 0 (shiftNormSq β hinv) p)
        + 1 / 2 * ∑ m,
            (hinv p k m
              - raisedShift hinv β p k * raisedShift hinv β p m / (N p * N p))
            * (2 * chartDeriv 0 (fun y => β y m) p
                + 2 * N p * chartDeriv (Fin.succ m) N p
                - chartDeriv (Fin.succ m) (shiftNormSq β hinv) p) := by
  simp only [adaptedChristoffel]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, slicedInv, slicedInvAt,
    Fin.cases_zero, Fin.cases_succ]
  have hfold : (fun y => -(N y * N y) + ∑ j, β y j * raisedShift hinv β y j)
      = fun y => slicedMetric N β h hinv y 0 0 := by
    funext y
    simp [slicedMetric, slicedMetricAt, Fin.cases_zero]
  rw [hfold, chartDeriv_slicedMetric_00 N β h hinv 0 p hNt hsh_t]
  have hsum : ∑ m : Fin 3, (hinv p k m
        - raisedShift hinv β p k * raisedShift hinv β p m / (N p * N p))
        * (chartDeriv 0 (fun y => β y m) p + chartDeriv 0 (fun y => β y m) p
          - chartDeriv (Fin.succ m) (fun y => slicedMetric N β h hinv y 0 0) p)
      = ∑ m : Fin 3, (hinv p k m
        - raisedShift hinv β p k * raisedShift hinv β p m / (N p * N p))
        * (2 * chartDeriv 0 (fun y => β y m) p
          + 2 * N p * chartDeriv (Fin.succ m) N p
          - chartDeriv (Fin.succ m) (shiftNormSq β hinv) p) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [chartDeriv_slicedMetric_00 N β h hinv (Fin.succ m) p (hNm m) (hsh_m m)]
    ring
  rw [hsum]
  have hL : ∑ m : Fin 3, (hinv p k m
        - raisedShift hinv β p k * raisedShift hinv β p m / (N p * N p))
        * (2 * chartDeriv 0 (fun y => β y m) p
          + 2 * N p * chartDeriv (Fin.succ m) N p
          - chartDeriv (Fin.succ m) (shiftNormSq β hinv) p)
      = ∑ m : Fin 3, hinv p k m
          * (2 * chartDeriv 0 (fun y => β y m) p
            + 2 * N p * chartDeriv (Fin.succ m) N p
            - chartDeriv (Fin.succ m) (shiftNormSq β hinv) p)
        - raisedShift hinv β p k / (N p * N p)
          * ∑ m : Fin 3, raisedShift hinv β p m
            * (2 * chartDeriv 0 (fun y => β y m) p
              + 2 * N p * chartDeriv (Fin.succ m) N p
              - chartDeriv (Fin.succ m) (shiftNormSq β hinv) p) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [hL]
  field_simp
  ring

/-- In the case of unit lapse and vanishing shift the time-time-time symbol
vanishes, `Γ^t_tt = 0`, as it does for the adapted slicing. -/
lemma slicedChristoffel_0_0_0_adapted (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) :
    adaptedChristoffel (slicedMetric (fun _ => 1) (fun _ _ => 0) h hinv)
        (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p 0 0 0 = 0 := by
  rw [slicedMetric_adapted]
  exact adaptedChristoffel_0_0_0 h _ p

/-- In the case of unit lapse and vanishing shift the time-space symbol vanishes,
`Γ^t_ti = 0`, as it does for the adapted slicing. -/
lemma slicedChristoffel_0_0_spatial_adapted (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i : Fin 3) :
    adaptedChristoffel (slicedMetric (fun _ => 1) (fun _ _ => 0) h hinv)
        (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p 0 0 (Fin.succ i) = 0 := by
  have h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 →
      slicedInv (fun _ => 1) (fun _ _ => 0) hinv y 0 l = 0 := by
    intro y l hl
    obtain rfl | ⟨i, rfl⟩ := l.eq_zero_or_eq_succ
    · exact absurd rfl hl
    · simp [slicedInv_adapted]
  rw [slicedMetric_adapted]
  exact adaptedChristoffel_0_0_spatial h _ h0 p i

/-- In the case of unit lapse and vanishing shift the symbol with two time indices
vanishes, `Γ^k_tt = 0`, as it does for the adapted slicing. -/
lemma slicedChristoffel_spatial_0_0_adapted (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (k : Fin 3) :
    adaptedChristoffel (slicedMetric (fun _ => 1) (fun _ _ => 0) h hinv)
        (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p (Fin.succ k) 0 0 = 0 := by
  rw [slicedMetric_adapted]
  exact adaptedChristoffel_0_spatial_0 h _ p k

/-- In the case of unit lapse and vanishing shift the mixed time symbol is
`Γ^k_ti = ½ h^{km}∂_t h_im`, as it is for the adapted slicing. -/
lemma slicedChristoffel_spatial_0_spatial_adapted
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (k i : Fin 3) :
    adaptedChristoffel (slicedMetric (fun _ => 1) (fun _ _ => 0) h hinv)
        (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p (Fin.succ k) 0 (Fin.succ i)
      = (1 / 2) * ∑ m, hinv p k m * chartDeriv 0 (fun y => h y i m) p := by
  have hcol : ∀ (y : Fin 4 → ℝ) (j : Fin 3),
      slicedInv (fun _ => 1) (fun _ _ => 0) hinv y (Fin.succ j) 0 = 0 := by
    intro y j
    simp [slicedInv_adapted]
  have hblk : ∀ (y : Fin 4 → ℝ) (j l : Fin 3),
      slicedInv (fun _ => 1) (fun _ _ => 0) hinv y (Fin.succ j) (Fin.succ l)
        = hinv y j l := by
    intro y j l
    simp [slicedInv_adapted]
  rw [slicedMetric_adapted]
  exact adaptedChristoffel_spatial_0_spatial h _ hinv hcol hblk p k i

/-!

## H. The lowered connection of a slice

-/

/-- The spatial block of the lowered symbol of a general slicing is the symbol of the
induced metric: `∑_μ g_{aμ}Γ^μ_{lb} = ∑_m h_{am}³Γ^m_{lb}`.  The shift cancels because
`∑_m h_{am}β^m = β_a`, which is why the Gauss relation carries no lapse or shift
terms even though the mixed symbols do. -/
lemma sum_slicedMetric_mul_slicedChristoffel_spatial (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (p : Fin 4 → ℝ) (a l b : Fin 3) :
    ∑ μ, slicedMetric N β h hinv p (Fin.succ a) μ
        * adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p
            μ (Fin.succ l) (Fin.succ b)
      = ∑ m, h p a m * spatialChristoffel h hinv p m l b := by
  -- the shift lowered again
  have hsum : ∑ m : Fin 3, h p a m * raisedShift hinv β p m = β p a := by
    rw [show ∑ m : Fin 3, h p a m * raisedShift hinv β p m
        = ∑ m : Fin 3, raisedShift hinv β p m * h p m a from
      Finset.sum_congr rfl (fun m _ => by rw [hsymm p a m, mul_comm])]
    exact sum_raisedShift_mul_h h hinv β hinvsymm hinv_inv p a
  -- the time symbol is minus the extrinsic curvature over the lapse
  have hNp : N p ≠ 0 := hN p
  have h0 : adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p
        0 (Fin.succ l) (Fin.succ b)
      = -(slicedExtrinsicCurvature N β h hinv p l b / N p) := by
    rw [slicedExtrinsicCurvature_eq N β h hinv p l b]
    field_simp
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, Fin.cases_zero, Fin.cases_succ, h0]
  have hm : ∀ m : Fin 3, adaptedChristoffel (slicedMetric N β h hinv)
        (slicedInv N β hinv) p (Fin.succ m) (Fin.succ l) (Fin.succ b)
      = spatialChristoffel h hinv p m l b
        + raisedShift hinv β p m / N p * slicedExtrinsicCurvature N β h hinv p l b :=
    fun m => slicedChristoffel_spatial N β h hinv p m l b
  simp only [hm]
  have hsplit : ∑ m : Fin 3, h p a m * (spatialChristoffel h hinv p m l b
        + raisedShift hinv β p m / N p * slicedExtrinsicCurvature N β h hinv p l b)
      = (∑ m : Fin 3, h p a m * spatialChristoffel h hinv p m l b)
        + ∑ m : Fin 3, h p a m * raisedShift hinv β p m / N p
            * slicedExtrinsicCurvature N β h hinv p l b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [hsplit]
  have hfac : ∑ m : Fin 3, h p a m * raisedShift hinv β p m / N p
        * slicedExtrinsicCurvature N β h hinv p l b
      = β p a / N p * slicedExtrinsicCurvature N β h hinv p l b := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
  rw [hfac]
  field_simp
  ring

/-!

## I. The Riemann tensor of a slice

-/

/-- The Riemann tensor of a slicing with its upper index lowered by the metric:
`⁴R_{abcd} = ∑_μ g_{aμ}⁴R^μ{}_{bcd}`.  This is the component the Gauss relation
constrains: the mixed component `⁴R^a{}_{bcd}` has its index raised with
`g^{am} = h^{am} - β^aβ^m/N²`, so the shift can be read off it, whereas the lowered
component is the one equal to the curvature of the induced metric plus the quadratic
extrinsic-curvature terms. -/
noncomputable def slicedRiemannLower (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun p a b c d => ∑ μ, slicedMetric N β h hinv p a μ
    * adaptedRiemann (slicedMetric N β h hinv) (slicedInv N β hinv) p μ b c d

/-- The lowered Riemann tensor of a slicing is antisymmetric in its last two indices. -/
lemma slicedRiemannLower_antisymm (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (a b c d : Fin 4) :
    slicedRiemannLower N β h hinv p a b c d
      = -slicedRiemannLower N β h hinv p a b d c := by
  simp only [slicedRiemannLower]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun μ _ => by rw [adaptedRiemann_antisymm]; ring)

/-- In the case of unit lapse and vanishing shift the lowered Riemann tensor of a
slicing is the lowered Riemann tensor of the adapted metric, so the definition is not
vacuous: the `μ = 0` term of the sum drops out because the shift vanishes. -/
lemma slicedRiemannLower_adapted (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ)
    (a b c d : Fin 3) :
    slicedRiemannLower (fun _ => 1) (fun _ _ => 0) h hinv p
        (Fin.succ a) (Fin.succ b) (Fin.succ c) (Fin.succ d)
      = ∑ m, h p a m * adaptedRiemann (adaptedMetric h)
          (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p
          (Fin.succ m) (Fin.succ b) (Fin.succ c) (Fin.succ d) := by
  simp only [slicedRiemannLower]
  rw [slicedMetric_adapted]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [adaptedMetric, adaptedMetricAt, Fin.cases_zero, Fin.cases_succ,
    zero_mul, zero_add]

/-- Contracting the extrinsic curvature with its first index raised against the
induced metric gives the extrinsic curvature back: `∑_m h_{am}K^m{}_c = K_{ac}`. -/
lemma sum_h_mul_extrinsicCurvatureMixed (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (p : Fin 4 → ℝ) (a c : Fin 3) :
    ∑ m, h p a m * extrinsicCurvatureMixed h ginv hinv p m c
      = extrinsicCurvature h ginv p a c := by
  -- the metric contracted with the inverse
  have hcomp : ∀ n : Fin 3, ∑ m, h p a m * hinv p m n = if a = n then 1 else 0 := by
    intro n
    rw [show ∑ m : Fin 3, h p a m * hinv p m n
        = ∑ m : Fin 3, hinv p n m * h p m a from
      Finset.sum_congr rfl (fun m _ => by rw [hinvsymm p m n, hsymm p a m, mul_comm])]
    simpa [eq_comm] using hinv_inv p n a
  simp only [extrinsicCurvatureMixed, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ n : Fin 3, ∑ m, h p a m
        * (hinv p m n * extrinsicCurvature h ginv p n c)
      = (∑ m, h p a m * hinv p m n) * extrinsicCurvature h ginv p n c := by
    intro n
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
  simp only [hstep, hcomp]
  rw [Finset.sum_eq_single a]
  · simp
  · intro n _ hne
    simp [show a ≠ n from fun h => hne h.symm]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Contracting the raised extrinsic curvature of a slicing against the induced
metric gives the extrinsic curvature back: `∑_m h_{am}K^m{}_c = K_{ac}`. -/
lemma sum_h_mul_slicedExtrinsicCurvatureMixed (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (p : Fin 4 → ℝ) (a c : Fin 3) :
    ∑ m, h p a m * slicedExtrinsicCurvatureMixed N β h hinv p m c
      = slicedExtrinsicCurvature N β h hinv p a c := by
  have hcomp : ∀ n : Fin 3, ∑ m, h p a m * hinv p m n = if a = n then 1 else 0 := by
    intro n
    rw [show ∑ m : Fin 3, h p a m * hinv p m n
        = ∑ m : Fin 3, hinv p n m * h p m a from
      Finset.sum_congr rfl (fun m _ => by rw [hinvsymm p m n, hsymm p a m, mul_comm])]
    simpa [eq_comm] using hinv_inv p n a
  simp only [slicedExtrinsicCurvatureMixed, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ n : Fin 3, ∑ m, h p a m
        * (hinv p m n * slicedExtrinsicCurvature N β h hinv p n c)
      = (∑ m, h p a m * hinv p m n) * slicedExtrinsicCurvature N β h hinv p n c := by
    intro n
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
  simp only [hstep, hcomp]
  rw [Finset.sum_eq_single a]
  · simp
  · intro n _ hne
    simp [show a ≠ n from fun h => hne h.symm]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The Gauss relation for the adapted metric, read off the lowered Riemann tensor of
a slicing: for unit lapse and vanishing shift a component spatial in all four indices
is the lowered Riemann tensor of the induced metric plus the quadratic terms of the
extrinsic curvature, `⁴R_{abcd} = ³R_{abcd} + K_{ac}K_{bd} - K_{ad}K_{bc}`, all indices
being lowered with `h`. -/
lemma slicedRiemannLower_spatial_adapted (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (p : Fin 4 → ℝ) (a b c d : Fin 3) :
    slicedRiemannLower (fun _ => 1) (fun _ _ => 0) h hinv p
        (Fin.succ a) (Fin.succ b) (Fin.succ c) (Fin.succ d)
      = (∑ m, h p a m * spatialRiemann h hinv p m b c d)
        + extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p a c
          * extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p b d
        - extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p a d
          * extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p b c := by
  have hcol : ∀ (y : Fin 4 → ℝ) (j : Fin 3),
      slicedInv (fun _ => 1) (fun _ _ => 0) hinv y (Fin.succ j) 0 = 0 := fun y j => by
    simp [slicedInv_adapted]
  have hblk : ∀ (y : Fin 4 → ℝ) (j l : Fin 3),
      slicedInv (fun _ => 1) (fun _ _ => 0) hinv y (Fin.succ j) (Fin.succ l) = hinv y j l :=
    fun y j l => by simp [slicedInv_adapted]
  have h00 : ∀ y : Fin 4 → ℝ,
      slicedInv (fun _ => 1) (fun _ _ => 0) hinv y 0 0 = -1 := fun y => by
    simp [slicedInv_adapted]
  have h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 →
      slicedInv (fun _ => 1) (fun _ _ => 0) hinv y 0 l = 0 := by
    intro y l hl
    obtain rfl | ⟨i, rfl⟩ := l.eq_zero_or_eq_succ
    · exact absurd rfl hl
    · simp [slicedInv_adapted]
  rw [slicedRiemannLower_adapted h hinv p a b c d]
  have hsp : ∀ m : Fin 3, adaptedRiemann (adaptedMetric h)
        (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p
        (Fin.succ m) (Fin.succ b) (Fin.succ c) (Fin.succ d)
      = spatialRiemann h hinv p m b c d
        + extrinsicCurvatureMixed h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) hinv p m c
          * extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p b d
        - extrinsicCurvatureMixed h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) hinv p m d
          * extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p b c :=
    fun m => adaptedRiemann_spatial h _ hinv hcol hblk h00 h0 hsymm p m b c d
  simp only [hsp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ m : Fin 3, h p a m
        * (extrinsicCurvatureMixed h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) hinv p m c
          * extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p b d)
      = (∑ m : Fin 3, h p a m
          * extrinsicCurvatureMixed h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) hinv p m c)
        * extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p b d := by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
  have h2 : ∑ m : Fin 3, h p a m
        * (extrinsicCurvatureMixed h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) hinv p m d
          * extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p b c)
      = (∑ m : Fin 3, h p a m
          * extrinsicCurvatureMixed h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) hinv p m d)
        * extrinsicCurvature h (slicedInv (fun _ => 1) (fun _ _ => 0) hinv) p b c := by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
  rw [h1, h2,
    sum_h_mul_extrinsicCurvatureMixed h _ hinv hsymm hinvsymm hinv_inv p a c,
    sum_h_mul_extrinsicCurvatureMixed h _ hinv hsymm hinvsymm hinv_inv p a d]

/-- The chart derivative of the time symbol is the chart derivative of `-K_ij/N`, its
value in terms of the extrinsic curvature. -/
lemma chartDeriv_slicedChristoffel_0_spatial_spatial (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0)
    (dir : Fin 4) (p : Fin 4 → ℝ) (i j : Fin 3) :
    chartDeriv dir (fun y => adaptedChristoffel (slicedMetric N β h hinv)
        (slicedInv N β hinv) y 0 (Fin.succ i) (Fin.succ j)) p
      = chartDeriv dir
          (fun y => -(slicedExtrinsicCurvature N β h hinv y i j / N y)) p := by
  congr 1
  funext y
  have hNy : N y ≠ 0 := hN y
  rw [slicedExtrinsicCurvature_eq N β h hinv y i j]
  field_simp

/-- The chart derivative of a spatial symbol is the chart derivative of its value in
terms of the induced symbols and the extrinsic curvature. -/
lemma chartDeriv_slicedChristoffel_spatial_spatial (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (dir : Fin 4) (p : Fin 4 → ℝ)
    (m i j : Fin 3) :
    chartDeriv dir (fun y => adaptedChristoffel (slicedMetric N β h hinv)
        (slicedInv N β hinv) y (Fin.succ m) (Fin.succ i) (Fin.succ j)) p
      = chartDeriv dir (fun y => spatialChristoffel h hinv y m i j
          + raisedShift hinv β y m / N y * slicedExtrinsicCurvature N β h hinv y i j) p := by
  congr 1
  funext y
  exact slicedChristoffel_spatial N β h hinv y m i j

/-- With a nonvanishing lapse and vanishing shift the time symbol is minus the
extrinsic curvature over the lapse, `Γ^t_ij = -K_ij/N`. -/
lemma slicedChristoffel_0_spatial_spatial_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0) (p : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p 0 (Fin.succ i) (Fin.succ j)
      = -(slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p i j / N p) := by
  have hNp : N p ≠ 0 := hN p
  rw [slicedExtrinsicCurvature_eq N (fun _ _ => 0) h hinv p i j]
  field_simp

/-- With vanishing shift the mixed time symbol is half the time derivative of the
induced metric lowered with the spatial inverse, `Γ^k_ti = ½ ∑_m h^{km}∂_t h_im`:
all the shift terms of the general formula drop out. -/
lemma slicedChristoffel_spatial_0_spatial_lapse_value (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (k i : Fin 3) :
    adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ k) 0 (Fin.succ i)
      = (1 / 2) * ∑ m, hinv p k m * chartDeriv 0 (fun y => h y i m) p := by
  simp only [adaptedChristoffel]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, slicedInv, slicedInvAt, raisedShift,
    Fin.cases_zero, Fin.cases_succ, chartDeriv_const, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_div, zero_add, add_zero, sub_zero]

/-- With vanishing shift the mixed time symbol is minus the lapse times the raised
extrinsic curvature, `Γ^k_ti = -N K^k{}_i`: symbol and curvature carry the same time
derivative of the induced metric, and the lapse relates them. -/
lemma slicedChristoffel_spatial_0_spatial_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (p : Fin 4 → ℝ) (k i : Fin 3) :
    adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ k) 0 (Fin.succ i)
      = -(N p) * ∑ m, hinv p k m * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p m i := by
  have hNp : N p ≠ 0 := hN p
  have hsy : ∀ m : Fin 3, chartDeriv 0 (fun y => h y m i) p
      = chartDeriv 0 (fun y => h y i m) p := by
    intro m
    simp only [chartDeriv]
    congr 1
    funext s
    exact hsymm _ m i
  have hstep : ∑ m : Fin 3, hinv p k m
        * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p m i
      = ∑ m : Fin 3, hinv p k m * (-(1 / (2 * N p))
          * chartDeriv 0 (fun y => h y i m) p) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [slicedExtrinsicCurvature, raisedShift, mul_zero, chartDeriv_const,
      Finset.sum_const_zero, zero_mul, zero_add, sub_zero, hsy m]
    field_simp
    ring
  rw [slicedChristoffel_spatial_0_spatial_lapse_value N h hinv p k i, hstep,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  field_simp

/-- A component of the four-dimensional Riemann tensor of a slicing, spatial in all four
indices, with a general lapse and vanishing shift: it is the Riemann tensor of the
induced metric plus the quadratic terms of the extrinsic curvature,
`⁴R^m{}_{bcd} = ³R^m{}_{bcd} + K^m{}_c K_{bd} - K^m{}_d K_{bc}`. -/
lemma slicedRiemann_spatial_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (p : Fin 4 → ℝ) (m b c d : Fin 3) :
    adaptedRiemann (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) (Fin.succ b) (Fin.succ c) (Fin.succ d)
      = spatialRiemann h hinv p m b c d
        + slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m c
          * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b d
        - slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m d
          * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b c := by
  have hNp : N p ≠ 0 := hN p
  -- the spatial symbols are those of the induced metric
  have hΓsp : ∀ (mm i j : Fin 3), adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ mm) (Fin.succ i) (Fin.succ j)
      = spatialChristoffel h hinv p mm i j := by
    intro mm i j
    rw [slicedChristoffel_spatial]
    simp [raisedShift]
  -- the derivatives of the spatial symbols are those of the induced symbols
  have hd1 : ∀ (dir : Fin 4), chartDeriv dir (fun y => adaptedChristoffel
        (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv) y
        (Fin.succ m) (Fin.succ d) (Fin.succ b)) p
      = chartDeriv dir (fun y => spatialChristoffel h hinv y m d b) p := by
    intro dir
    rw [chartDeriv_slicedChristoffel_spatial_spatial N (fun _ _ => 0) h hinv dir p m d b]
    simp [raisedShift]
  have hd2 : ∀ (dir : Fin 4), chartDeriv dir (fun y => adaptedChristoffel
        (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv) y
        (Fin.succ m) (Fin.succ c) (Fin.succ b)) p
      = chartDeriv dir (fun y => spatialChristoffel h hinv y m c b) p := by
    intro dir
    rw [chartDeriv_slicedChristoffel_spatial_spatial N (fun _ _ => 0) h hinv dir p m c b]
    simp [raisedShift]
  -- the two products, split into their time and spatial parts
  have hprod : ∀ (x y : Fin 3), (∑ lam : Fin 4, adaptedChristoffel
        (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv) p
        (Fin.succ m) (Fin.succ x) lam * adaptedChristoffel
        (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv) p
        lam (Fin.succ y) (Fin.succ b))
      = slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m x
          * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p y b
        + ∑ n : Fin 3, spatialChristoffel h hinv p m x n * spatialChristoffel h hinv p n y b := by
    intro x y
    rw [Fin.sum_univ_succ]
    rw [show adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) (Fin.succ x) 0
        = adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) 0 (Fin.succ x) from
      slicedChristoffel_symm_lower N (fun _ _ => 0) h hinv hsymm p
        (Fin.succ m) (Fin.succ x) 0]
    rw [slicedChristoffel_spatial_0_spatial_lapse N h hinv hN hsymm p m x,
      slicedChristoffel_0_spatial_spatial_lapse N h hinv hN p y b]
    simp only [hΓsp, slicedExtrinsicCurvatureMixed]
    rw [add_left_inj]
    field_simp
  simp only [adaptedRiemann]
  rw [hd1 (Fin.succ c), hd2 (Fin.succ d), hprod c d, hprod d c]
  simp only [spatialRiemann]
  rw [slicedExtrinsicCurvature_comm N (fun _ _ => 0) h hinv hsymm p b c,
    slicedExtrinsicCurvature_comm N (fun _ _ => 0) h hinv hsymm p d b]
  ring

/-- The Gauss relation with a general lapse and vanishing shift: the lowered Riemann
tensor of a slicing is the lowered Riemann tensor of the induced metric plus the
quadratic terms of the extrinsic curvature,
`⁴R_{abcd} = ³R_{abcd} + K_{ac}K_{bd} - K_{ad}K_{bc}`, the lapse appearing only through
`K` and the induced metric. -/
lemma slicedRiemannLower_spatial_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (p : Fin 4 → ℝ) (a b c d : Fin 3) :
    slicedRiemannLower N (fun _ _ => 0) h hinv p
        (Fin.succ a) (Fin.succ b) (Fin.succ c) (Fin.succ d)
      = (∑ m, h p a m * spatialRiemann h hinv p m b c d)
        + slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p a c
          * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b d
        - slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p a d
          * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b c := by
  have hR := slicedRiemann_spatial_lapse N h hinv hN hsymm p
  simp only [slicedRiemannLower]
  conv_lhs => rw [Fin.sum_univ_succ]
  simp only [slicedMetric, slicedMetricAt, Fin.cases_zero, Fin.cases_succ,
    zero_mul, zero_add]
  simp only [hR, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hfac1 : ∑ m : Fin 3, h p a m * (slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m c
        * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b d)
      = slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p a c
        * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b d := by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, sum_h_mul_slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv
      hsymm hinvsymm hinv_inv p a c]
  have hfac2 : ∑ m : Fin 3, h p a m * (slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m d
        * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b c)
      = slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p a d
        * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b c := by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, sum_h_mul_slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv
      hsymm hinvsymm hinv_inv p a d]
  rw [hfac1, hfac2]

/-- The spatial part of the contraction giving the spatial components of the Ricci
tensor, with a general lapse and vanishing shift: it is the Ricci tensor of the induced
metric plus the trace of the extrinsic curvature times the curvature less the
contraction of two curvatures, `∑_a ⁴R^a{}_{iaj} = ³R_ij + K K_ij - K_i{}^m K_{mj}`.
The remaining contribution to `⁴R_ij` is the mixed component `⁴R^0{}_{i0j}`. -/
lemma sum_slicedRiemann_spatial_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ p : Fin 4 → ℝ, N p ≠ 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (p : Fin 4 → ℝ) (i j : Fin 3) :
    (∑ a : Fin 3, adaptedRiemann (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ a) (Fin.succ i) (Fin.succ a) (Fin.succ j))
      = spatialRicci h hinv p i j
        + (∑ a, slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p a a)
          * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p i j
        - ∑ a, slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p a j
            * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p i a := by
  simp only [slicedRiemann_spatial_lapse N h hinv hN hsymm p, spatialRicci,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]

/-- With vanishing shift the time-time time symbol is the logarithmic derivative of the
lapse, `Γ^t{}_{tt} = ∂_t N / N`. -/
lemma slicedChristoffel_0_0_0_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ)
    (hNt : DifferentiableAt ℝ (fun s => N (withCoord p 0 s)) (p 0))
    (hNm : ∀ m, DifferentiableAt ℝ (fun s => N (withCoord p (Fin.succ m) s))
      (p (Fin.succ m))) (hNp : N p ≠ 0) :
    adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv)
        p 0 0 0
      = chartDeriv 0 N p / N p := by
  have hzero : shiftNormSq (fun _ _ => 0) hinv = fun _ => 0 := by
    funext y
    simp [shiftNormSq, raisedShift]
  rw [slicedChristoffel_0_0_0 N (fun _ _ => 0) h hinv p hNt (by simp [hzero])
    hNm (fun m => by simp [hzero]), hzero, chartDeriv_const]
  simp [raisedShift]
  field_simp

/-- With vanishing shift the mixed time symbol is the logarithmic derivative of the
lapse, `Γ^t{}_{ti} = ∂_i N / N`. -/
lemma slicedChristoffel_0_0_spatial_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (i : Fin 3)
    (hN : DifferentiableAt ℝ (fun s => N (withCoord p (Fin.succ i) s)) (p (Fin.succ i)))
    (hNp : N p ≠ 0) :
    adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv)
        p 0 0 (Fin.succ i)
      = chartDeriv (Fin.succ i) N p / N p := by
  have hzero : shiftNormSq (fun _ _ => 0) hinv = fun _ => 0 := by
    funext y
    simp [shiftNormSq, raisedShift]
  rw [slicedChristoffel_0_0_spatial N (fun _ _ => 0) h hinv p i hN (by simp [hzero]),
    hzero, chartDeriv_const]
  simp [raisedShift]
  field_simp

/-- The symbols of a slicing are symmetric in their two lower indices. -/
lemma slicedChristoffel_symm (N : (Fin 4 → ℝ) → ℝ) (β : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (p : Fin 4 → ℝ) (k i j : Fin 4) :
    adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p k i j
      = adaptedChristoffel (slicedMetric N β h hinv) (slicedInv N β hinv) p k j i := by
  have hsym : ∀ l : Fin 4, chartDeriv l (fun y => slicedMetric N β h hinv y i j) p
      = chartDeriv l (fun y => slicedMetric N β h hinv y j i) p := by
    intro l
    simp only [chartDeriv]
    congr 1
    funext s
    exact slicedMetric_symm N β h hinv hsymm (withCoord p l s) i j
  simp only [adaptedChristoffel]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [hsym l]
  ring

/-- The mixed component of the four-dimensional Riemann tensor with vanishing shift:
`⁴R^t{}_{itj} = -∂_t(K_{ji}/N) - ∂_j(∂_iN/N) + (∂_tN/N)(-K_{ji}/N)
+ (∂_mN/N)³Γ^m{}_{ji} - (∂_jN/N)(∂_iN/N) - K_{jm}K^m{}_i`. Here the lapse enters not
only through `K` but also through its second logarithmic derivatives, the time symbol
`Γ^t{}_{ti} = ∂_iN/N` being differentiated once more. -/
lemma slicedRiemann_0_spatial_0_spatial_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hNp : ∀ y : Fin 4 → ℝ, N y ≠ 0)
    (hNt : ∀ y : Fin 4 → ℝ, DifferentiableAt ℝ (fun s => N (withCoord y 0 s)) (y 0))
    (hNm : ∀ (y : Fin 4 → ℝ) (m : Fin 3), DifferentiableAt ℝ
      (fun s => N (withCoord y (Fin.succ m) s)) (y (Fin.succ m)))
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (p : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedRiemann (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv)
        p 0 (Fin.succ i) 0 (Fin.succ j)
      = chartDeriv 0 (fun y => -(slicedExtrinsicCurvature N (fun _ _ => 0) h hinv y j i / N y)) p
        - chartDeriv (Fin.succ j) (fun y => chartDeriv (Fin.succ i) N y / N y) p
        + (chartDeriv 0 N p / N p)
            * -(slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p j i / N p)
        + ∑ m, (chartDeriv (Fin.succ m) N p / N p) * spatialChristoffel h hinv p m j i
        - (chartDeriv (Fin.succ j) N p / N p) * (chartDeriv (Fin.succ i) N p / N p)
        - ∑ m, slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p j m
            * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m i := by
  simp only [adaptedRiemann]
  rw [chartDeriv_slicedChristoffel_0_spatial_spatial N (fun _ _ => 0) h hinv hNp 0 p j i]
  have hΓ : (fun y => adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) y 0 0 (Fin.succ i))
      = fun y => chartDeriv (Fin.succ i) N y / N y := by
    funext y
    exact slicedChristoffel_0_0_spatial_lapse N h hinv y i (hNm y i) (hNp y)
  rw [hΓ]
  have hS1 : ∑ lam : Fin 4, adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p 0 0 lam
        * adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p lam (Fin.succ j) (Fin.succ i)
      = (chartDeriv 0 N p / N p)
          * -(slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p j i / N p)
        + ∑ m, (chartDeriv (Fin.succ m) N p / N p) * spatialChristoffel h hinv p m j i := by
    rw [Fin.sum_univ_succ,
      slicedChristoffel_0_0_0_lapse N h hinv p (hNt p) (fun m => hNm p m) (hNp p),
      slicedChristoffel_0_spatial_spatial_lapse N h hinv hNp p j i]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [slicedChristoffel_0_0_spatial_lapse N h hinv p m (hNm p m) (hNp p),
      slicedChristoffel_spatial N (fun _ _ => 0) h hinv p m j i]
    simp [raisedShift]
  have hS2 : ∑ lam : Fin 4, adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p 0 (Fin.succ j) lam
        * adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p lam 0 (Fin.succ i)
      = (chartDeriv (Fin.succ j) N p / N p) * (chartDeriv (Fin.succ i) N p / N p)
        + ∑ m, slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p j m
            * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m i := by
    have hsym0 : adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p 0 (Fin.succ j) 0
        = adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p 0 0 (Fin.succ j) :=
      slicedChristoffel_symm N (fun _ _ => 0) h hinv hsymm p 0 (Fin.succ j) 0
    rw [Fin.sum_univ_succ, hsym0,
      slicedChristoffel_0_0_spatial_lapse N h hinv p j (hNm p j) (hNp p),
      slicedChristoffel_0_0_spatial_lapse N h hinv p i (hNm p i) (hNp p)]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [slicedChristoffel_0_spatial_spatial_lapse N h hinv hNp p j m,
      slicedChristoffel_spatial_0_spatial_lapse N h hinv hNp hsymm p m i]
    have hNp' : N p ≠ 0 := hNp p
    field_simp
    simp only [slicedExtrinsicCurvatureMixed]
  rw [hS1, hS2]
  ring

/-- The two contractions of the extrinsic curvature with its mixed form coincide, the
contraction raised on the left with its partner on the right: `∑_m K^m{}_j K_{im}
= ∑_m K_{jm}K^m{}_i`. -/
lemma slicedExtrinsicCurvature_contract_swap (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (p : Fin 4 → ℝ) (i j : Fin 3) :
    ∑ m, slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m j
        * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p i m
      = ∑ m, slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p j m
          * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m i := by
  have hK : ∀ a b : Fin 3, slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p a b
      = slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p b a :=
    fun a b => slicedExtrinsicCurvature_comm N (fun _ _ => 0) h hinv hsymm p a b
  simp only [slicedExtrinsicCurvatureMixed, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  rw [hinvsymm p m k, hK k j, hK i m]
  ring

/-- The Ricci tensor of a slicing: `⁴R_ij = ∑_k ⁴R^k{}_{ikj}`. -/
noncomputable def slicedRicci (N : (Fin 4 → ℝ) → ℝ)
    (β : (Fin 4 → ℝ) → Fin 3 → ℝ) (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ k, adaptedRiemann (slicedMetric N β h hinv) (slicedInv N β hinv) p k i k j

/-- The spatial components of the Ricci tensor of a slicing with a general lapse and
vanishing shift: the Ricci tensor of the induced metric, the time derivative of the
extrinsic curvature over the lapse, the second logarithmic derivatives of the lapse, the
trace term and the quadratic contraction,
`⁴R_ij = ³R_ij - ∂_t(K_{ji}/N) - ∂_j(∂_iN/N) + (∂_tN/N)(-K_{ji}/N) + (∂_mN/N)³Γ^m{}_{ji}
- (∂_jN/N)(∂_iN/N) + K K_ij - 2K_{jm}K^m{}_i`. -/
lemma slicedRicci_spatial_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hNp : ∀ y : Fin 4 → ℝ, N y ≠ 0)
    (hNt : ∀ y : Fin 4 → ℝ, DifferentiableAt ℝ (fun s => N (withCoord y 0 s)) (y 0))
    (hNm : ∀ (y : Fin 4 → ℝ) (m : Fin 3), DifferentiableAt ℝ
      (fun s => N (withCoord y (Fin.succ m) s)) (y (Fin.succ m)))
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (p : Fin 4 → ℝ) (i j : Fin 3) :
    slicedRicci N (fun _ _ => 0) h hinv p (Fin.succ i) (Fin.succ j)
      = spatialRicci h hinv p i j
        - chartDeriv 0 (fun y => slicedExtrinsicCurvature N (fun _ _ => 0) h hinv y j i / N y) p
        - chartDeriv (Fin.succ j) (fun y => chartDeriv (Fin.succ i) N y / N y) p
        + (chartDeriv 0 N p / N p)
            * -(slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p j i / N p)
        + ∑ m, (chartDeriv (Fin.succ m) N p / N p) * spatialChristoffel h hinv p m j i
        - (chartDeriv (Fin.succ j) N p / N p) * (chartDeriv (Fin.succ i) N p / N p)
        + (∑ a, slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p a a)
          * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p i j
        - 2 * ∑ m, slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p j m
            * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m i := by
  simp only [slicedRicci]
  rw [Fin.sum_univ_succ,
    slicedRiemann_0_spatial_0_spatial_lapse N h hinv hNp hNt hNm hsymm p i j,
    sum_slicedRiemann_spatial_lapse N h hinv hNp hsymm p i j]
  rw [slicedExtrinsicCurvature_contract_swap N h hinv hsymm hinvsymm p i j, chartDeriv_neg]
  ring

/-- The purely temporal component of the four-dimensional Riemann tensor vanishes, the
symbols being symmetric in their two lower indices. -/
lemma slicedRiemann_0_0_0_0 (N : (Fin 4 → ℝ) → ℝ) (β : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) :
    adaptedRiemann (slicedMetric N β h hinv) (slicedInv N β hinv) p 0 0 0 0 = 0 := by
  simp only [adaptedRiemann]
  ring

/-- With vanishing shift the time-time symbol with a spatial upper index is the gradient
of the lapse raised with the induced metric, `Γ^k{}_{tt} = N h^{km}∂_m N`: it vanishes
exactly when the lapse is constant on the slice. -/
lemma slicedChristoffel_spatial_0_0_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (k : Fin 3)
    (hNt : DifferentiableAt ℝ (fun s => N (withCoord p 0 s)) (p 0))
    (hNm : ∀ m, DifferentiableAt ℝ (fun s => N (withCoord p (Fin.succ m) s))
      (p (Fin.succ m))) :
    adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv)
        p (Fin.succ k) 0 0
      = N p * ∑ m, hinv p k m * chartDeriv (Fin.succ m) N p := by
  have hzero : shiftNormSq (fun _ _ => 0) hinv = fun _ => 0 := by
    funext y
    simp [shiftNormSq, raisedShift]
  have hshift : ∀ m : Fin 3, raisedShift hinv (fun _ _ => 0) p m = 0 := by
    intro m
    simp [raisedShift]
  rw [slicedChristoffel_spatial_0_0 N (fun _ _ => 0) h hinv p k hNt (by simp [hzero])
    hNm (fun m => by simp [hzero]), hzero]
  simp only [hshift, mul_zero, zero_mul, zero_div, zero_add, add_zero, sub_zero,
    chartDeriv_const]
  have hfac : ∑ m : Fin 3, hinv p k m * (2 * N p * chartDeriv (Fin.succ m) N p)
      = (2 * N p) * ∑ m, hinv p k m * chartDeriv (Fin.succ m) N p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [hfac]
  ring

/-- The component `⁴R^m{}_{tmt}` of the four-dimensional Riemann tensor with a general
lapse and vanishing shift: the Laplacian of the lapse, the time derivative of the mixed
curvature, the gradient terms and the quadratic contraction,
`⁴R^m{}_{tmt} = ∂_m(N h^{mk}∂_kN) + N ∂_tK^m{}_m + N ³Γ^m{}_{mk}h^{kl}∂_lN
- (h^{mk}∂_kN)(∂_mN) - N²K^m{}_kK^k{}_m`. -/
lemma slicedRiemann_spatial_0_spatial_0_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (m : Fin 3)
    (hNp : ∀ y : Fin 4 → ℝ, N y ≠ 0)
    (hNt : ∀ y : Fin 4 → ℝ, DifferentiableAt ℝ (fun s => N (withCoord y 0 s)) (y 0))
    (hNm : ∀ (y : Fin 4 → ℝ) (k : Fin 3), DifferentiableAt ℝ
      (fun s => N (withCoord y (Fin.succ k) s)) (y (Fin.succ k)))
    (hKt : DifferentiableAt ℝ
      (fun s => slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv (withCoord p 0 s) m m)
      (p 0))
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i) :
    adaptedRiemann (slicedMetric N (fun _ _ => 0) h hinv) (slicedInv N (fun _ _ => 0) hinv)
        p (Fin.succ m) 0 (Fin.succ m) 0
      = chartDeriv (Fin.succ m) (fun y => N y * ∑ k, hinv y m k * chartDeriv (Fin.succ k) N y) p
        + N p * chartDeriv 0 (fun y => slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv y m m) p
        + ∑ k, N p * spatialChristoffel h hinv p m m k
            * (∑ l, hinv p k l * chartDeriv (Fin.succ l) N p)
        - (∑ k, hinv p m k * chartDeriv (Fin.succ k) N p) * chartDeriv (Fin.succ m) N p
        - N p ^ 2 * ∑ k, slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m k
            * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p k m := by
  simp only [adaptedRiemann]
  have h1 : (fun y => adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) y (Fin.succ m) 0 0)
      = fun y => N y * ∑ k, hinv y m k * chartDeriv (Fin.succ k) N y := by
    funext y
    exact slicedChristoffel_spatial_0_0_lapse N h hinv y m (hNt y) (fun k => hNm y k)
  have h2 : (fun y => adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) y (Fin.succ m) (Fin.succ m) 0)
      = fun y => -(N y * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv y m m) := by
    funext y
    simp only [slicedExtrinsicCurvatureMixed]
    rw [slicedChristoffel_symm N (fun _ _ => 0) h hinv hsymm y (Fin.succ m) (Fin.succ m) 0,
      slicedChristoffel_spatial_0_spatial_lapse N h hinv hNp hsymm y m m, neg_mul]
  rw [h1, h2, chartDeriv_neg,
    chartDeriv_mul 0 N (fun y => slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv y m m)
      p (hNt p) hKt]
  have hS3 : ∑ lam : Fin 4, adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) (Fin.succ m) lam
        * adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p lam 0 0
      = -(slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m m) * chartDeriv 0 N p
        + ∑ k, N p * spatialChristoffel h hinv p m m k
            * (∑ l, hinv p k l * chartDeriv (Fin.succ l) N p) := by
    have hsym0 : adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) (Fin.succ m) 0
        = adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) 0 (Fin.succ m) :=
      slicedChristoffel_symm N (fun _ _ => 0) h hinv hsymm p (Fin.succ m) (Fin.succ m) 0
    rw [Fin.sum_univ_succ, hsym0, slicedChristoffel_spatial_0_spatial_lapse N h hinv hNp hsymm p m m,
      slicedChristoffel_0_0_0_lapse N h hinv p (hNt p) (fun k => hNm p k) (hNp p)]
    have hk : ∑ k : Fin 3, adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) (Fin.succ m) (Fin.succ k)
          * adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
            (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ k) 0 0
        = ∑ k : Fin 3, N p * spatialChristoffel h hinv p m m k
            * (∑ l, hinv p k l * chartDeriv (Fin.succ l) N p) :=
      Finset.sum_congr rfl (fun k _ => by
        rw [slicedChristoffel_spatial N (fun _ _ => 0) h hinv p m m k,
          slicedChristoffel_spatial_0_0_lapse N h hinv p k (hNt p) (fun l => hNm p l)]
        simp [raisedShift]
        ring)
    rw [hk]
    have hfirst : (-(N p) * ∑ k, hinv p m k
          * slicedExtrinsicCurvature N (fun _ _ => 0) h hinv p k m)
          * (chartDeriv 0 N p / N p)
        = -(slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m m)
            * chartDeriv 0 N p := by
      simp only [slicedExtrinsicCurvatureMixed]
      have hNp' : N p ≠ 0 := hNp p
      field_simp
    rw [hfirst]
  have hS4 : ∑ lam : Fin 4, adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
        (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) 0 lam
        * adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p lam (Fin.succ m) 0
      = (∑ k, hinv p m k * chartDeriv (Fin.succ k) N p) * chartDeriv (Fin.succ m) N p
        + N p ^ 2 * ∑ k, slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m k
            * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p k m := by
    have hsym1 : adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p 0 (Fin.succ m) 0
        = adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p 0 0 (Fin.succ m) :=
      slicedChristoffel_symm N (fun _ _ => 0) h hinv hsymm p 0 (Fin.succ m) 0
    rw [Fin.sum_univ_succ, slicedChristoffel_spatial_0_0_lapse N h hinv p m (hNt p)
      (fun k => hNm p k), hsym1,
      slicedChristoffel_0_0_spatial_lapse N h hinv p m (hNm p m) (hNp p)]
    have hk : ∑ k : Fin 3, adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
          (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ m) 0 (Fin.succ k)
          * adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
            (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ k) (Fin.succ m) 0
        = ∑ k : Fin 3, N p ^ 2 * (slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m k
            * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p k m) :=
      Finset.sum_congr rfl (fun k _ => by
        have hsym2 : adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
              (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ k) (Fin.succ m) 0
            = adaptedChristoffel (slicedMetric N (fun _ _ => 0) h hinv)
              (slicedInv N (fun _ _ => 0) hinv) p (Fin.succ k) 0 (Fin.succ m) :=
          slicedChristoffel_symm N (fun _ _ => 0) h hinv hsymm p (Fin.succ k) (Fin.succ m) 0
        rw [slicedChristoffel_spatial_0_spatial_lapse N h hinv hNp hsymm p m k, hsym2,
          slicedChristoffel_spatial_0_spatial_lapse N h hinv hNp hsymm p k m]
        simp only [slicedExtrinsicCurvatureMixed]
        ring)
    rw [hk, ← Finset.mul_sum]
    have hfirst : (N p * ∑ k, hinv p m k * chartDeriv (Fin.succ k) N p)
          * (chartDeriv (Fin.succ m) N p / N p)
        = (∑ k, hinv p m k * chartDeriv (Fin.succ k) N p) * chartDeriv (Fin.succ m) N p := by
      have hNp' : N p ≠ 0 := hNp p
      field_simp
    rw [hfirst]
  rw [hS3, hS4]
  ring

/-- The time-time component of the Ricci tensor of a slicing with a general lapse and
vanishing shift: the lapse Laplacian, the time derivative of the mixed curvature, the
gradient terms and the quadratic contraction, summed over the spatial index. -/
lemma slicedRicci_0_0_lapse (N : (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (p : Fin 4 → ℝ)
    (hNp : ∀ y : Fin 4 → ℝ, N y ≠ 0)
    (hNt : ∀ y : Fin 4 → ℝ, DifferentiableAt ℝ (fun s => N (withCoord y 0 s)) (y 0))
    (hNm : ∀ (y : Fin 4 → ℝ) (k : Fin 3), DifferentiableAt ℝ
      (fun s => N (withCoord y (Fin.succ k) s)) (y (Fin.succ k)))
    (hKt : ∀ m : Fin 3, DifferentiableAt ℝ
      (fun s => slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv (withCoord p 0 s) m m)
      (p 0))
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i) :
    slicedRicci N (fun _ _ => 0) h hinv p 0 0
      = ∑ m, (chartDeriv (Fin.succ m)
            (fun y => N y * ∑ k, hinv y m k * chartDeriv (Fin.succ k) N y) p
          + N p * chartDeriv 0
              (fun y => slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv y m m) p
          + ∑ k, N p * spatialChristoffel h hinv p m m k
              * (∑ l, hinv p k l * chartDeriv (Fin.succ l) N p)
          - (∑ k, hinv p m k * chartDeriv (Fin.succ k) N p) * chartDeriv (Fin.succ m) N p
          - N p ^ 2 * ∑ k, slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p m k
              * slicedExtrinsicCurvatureMixed N (fun _ _ => 0) h hinv p k m) := by
  simp only [slicedRicci]
  rw [Fin.sum_univ_succ,
    slicedRiemann_0_0_0_0 N (fun _ _ => 0) h hinv p, zero_add]
  exact Finset.sum_congr rfl (fun m _ =>
    slicedRiemann_spatial_0_spatial_0_lapse N h hinv p m hNp hNt hNm (hKt m) hsymm)

end GeneralRelativity
