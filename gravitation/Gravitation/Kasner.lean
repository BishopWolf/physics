/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Gravitation.SobolevInitialData
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!

# Anisotropic Bianchi I data and the Kasner development

## i. Overview

Every constraint solution in the ADM section of `SobolevInitialData` is isotropic: the
spatial metric is a conformal factor times the identity, so the extrinsic curvature is
proportional to the metric and the data are symmetric under spatial rotations.  This
module records the first anisotropic constraint solution.  On the flat spatial metric,
the diagonal extrinsic curvature `K_{ij} = -p_i δ_{ij}` has trace `-(p₁+p₂+p₃)` and
square `p₁²+p₂²+p₃²`, so the Hamiltonian constraint vanishes exactly when the Kasner
conditions `Σ p_i = Σ p_i² = 1` hold, and the momentum constraint vanishes because `K`
does not depend on the spatial coordinates.

The diagonal Bianchi I metric `h_{ij}(t) = (1+t)^{2p_i} δ_{ij}` with extrinsic curvature
`K_{ij}(t) = -p_i (1+t)^{2p_i-1} δ_{ij}` is the exact vacuum Kasner development of those
data: its trace is `-1/(1+t)` and its mixed components are `-p_i/(1+t)`, the closed forms
the numerical pass checks against the Einstein tensor of the four-dimensional metric.

## ii. Key results

- `KasnerExponents` : the exponents with `Σ p_i = Σ p_i² = 1`.
- `kasnerExtrinsic` : the anisotropic diagonal extrinsic curvature `K_{ij} = -p_i δ_{ij}`.
- `kasner_data_constraints` : the anisotropic data solve both ADM constraints.
- `kasnerSpatialMetric`, `kasnerSpatialMetricInv`, `kasnerExtrinsicAt` : the Bianchi I
  metric, its inverse and the extrinsic curvature along the Kasner flow.
- `kasner_trace_flow` : the trace of the extrinsic curvature is `-1/(1+t)`.
- `kasnerMixedExtrinsic` : the mixed components `K^i_j = -p_i/(1+t) δ^i_j`.
- `kasner_metric_flow`, `kasner_mixed_flow` : the Kasner development obeys
  `∂ₜh_{ij} = -2K_{ij}` and `∂ₜK^i_j = (tr K) K^i_j`.
- `kasner_mixed_sq_flow` : the shear invariant is `K^i_j K^j_i = 1/(1+t)²`.

## iii. Table of contents

- A. Anisotropic constraint data
- B. The Kasner flow
- C. Flow of the development

## iv. References

* E. Kasner, *Geometrical theorems on Einstein's cosmological equations*, Amer. J. Math.
  43, pp. 217–221 (1921).
* E. Gourgoulhon, *3+1 Formalism in General Relativity: Bases of Numerical Relativity*,
  Lecture Notes in Physics 846, Springer (2012), Ch. 4. [ref: Gourgoulhon2012, Ch. 4]
-/

@[expose] public section

namespace GeneralRelativity.InitialData

open GeneralRelativity.CoordinateCurvature GeneralRelativity.Metrics GeneralRelativity.Tensors

/-!
## A. Anisotropic constraint data
-/

/-- Kasner exponents: they sum to one and their squares sum to one, which is exactly
the pair of algebraic conditions under which anisotropic diagonal data solve the
vacuum constraints. -/
structure KasnerExponents where
  /-- The three Kasner exponents. -/
  p : Fin 3 → ℝ
  /-- `p₁ + p₂ + p₃ = 1`. -/
  sum_eq_one : p 0 + p 1 + p 2 = 1
  /-- `p₁² + p₂² + p₃² = 1`. -/
  sq_sum_eq_one : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1

/-- The anisotropic diagonal extrinsic curvature `K_{ij} = -p_i δ_{ij}` of Kasner data
on the flat slice. -/
noncomputable def kasnerExtrinsic (K : KasnerExponents) : Tensor2 3 :=
  fun i j => if i = j then -(K.p i) else 0

/-- **Anisotropic diagonal data solve both vacuum constraints.** On the flat spatial
metric, `K_{ij} = -p_i δ_{ij}` has `tr K = -(p₁+p₂+p₃)` and
`K_{ij}K^{ij} = p₁²+p₂²+p₃²`, so the Hamiltonian constraint vanishes exactly when the
Kasner conditions hold; being spatially constant, `K` satisfies the momentum
constraint identically. This is the first non-symmetric, anisotropic constraint
solution in the development. -/
lemma kasner_trace_data (K : KasnerExponents) :
    (∑ i : Fin 3, ∑ j : Fin 3, (1 : Tensor2 3) i j * kasnerExtrinsic K i j) = -1 := by
  simp [kasnerExtrinsic, Matrix.one_apply, Fin.sum_univ_three, K.sum_eq_one]

lemma kasner_sq_data (K : KasnerExponents) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (1 : Tensor2 3) i a * (1 : Tensor2 3) j b
          * kasnerExtrinsic K i j * kasnerExtrinsic K a b) = 1 := by
  simp [kasnerExtrinsic, Matrix.one_apply, Fin.sum_univ_three]
  simpa [pow_two] using K.sq_sum_eq_one

lemma kasner_data_constraints (K : KasnerExponents) (x : SpaceChart) :
    hamiltonianConstraintOf (fun _ => (1 : Tensor2 3)) (fun _ => (1 : Tensor2 3))
        (fun _ => kasnerExtrinsic K) x = 0 ∧
      ∀ i : Fin 3, momentumConstraintOf (fun _ => (1 : Tensor2 3))
        (fun _ => kasnerExtrinsic K) x i = 0 := by
  have hS : spatialScalarCurvOf (fun _ => (1 : Tensor2 3)) (fun _ => (1 : Tensor2 3)) x = 0 :=
    GeneralRelativity.Tensors.Ricci.ricciScalar_const _ _ (1 : Tensor2 3) (fun _ => rfl) x
  constructor
  · simp only [hamiltonianConstraintOf, hS, kasner_trace_data, kasner_sq_data]
    norm_num
  · intro i
    simp only [momentumConstraintOf, kasnerExtrinsic, Matrix.one_apply]
    simp [CoordinateCurvature.coordDeriv_const]

/-!
## B. The Kasner flow
-/

/-- The `i`-th Kasner scale factor `(1 + t)^{2 p_i}`. -/
noncomputable def kasnerScale (p : ℝ) (t : ℝ) : ℝ := (1 + t) ^ (2 * p)

lemma kasnerScale_pos (p : ℝ) (t : ℝ) (ht : 0 < 1 + t) : 0 < kasnerScale p t :=
  Real.rpow_pos_of_pos ht _

lemma kasnerScale_add (p q : ℝ) (t : ℝ) (ht : 0 < 1 + t) :
    kasnerScale p t * kasnerScale q t = kasnerScale (p + q) t := by
  simp only [kasnerScale, ← Real.rpow_add ht]
  congr 1
  ring

lemma kasnerScale_sub_half (p : ℝ) (t : ℝ) : kasnerScale (p - 1 / 2) t = (1 + t) ^ (2 * p - 1) := by
  simp only [kasnerScale]
  congr 1
  ring

/-- The Kasner spatial metric `h_{ij}(t) = (1 + t)^{2 p_i} δ_{ij}`. -/
noncomputable def kasnerSpatialMetric (K : KasnerExponents) (t : ℝ) : Tensor2 3 :=
  fun i j => if i = j then kasnerScale (K.p i) t else 0

/-- The inverse of the Kasner spatial metric, `h^{ij} = (1 + t)^{-2 p_i} δ^{ij}`. -/
noncomputable def kasnerSpatialMetricInv (K : KasnerExponents) (t : ℝ) : Tensor2 3 :=
  fun i j => if i = j then kasnerScale (-(K.p i)) t else 0

/-- The Kasner extrinsic curvature `K_{ij}(t) = -p_i (1 + t)^{2 p_i - 1} δ_{ij}`. -/
noncomputable def kasnerExtrinsicAt (K : KasnerExponents) (t : ℝ) : Tensor2 3 :=
  fun i j => if i = j then -(K.p i) * kasnerScale (K.p i - 1 / 2) t else 0

lemma kasner_diag_inv_extr (K : KasnerExponents) (t : ℝ) (ht : 0 < 1 + t) (i : Fin 3) :
    kasnerSpatialMetricInv K t i i * kasnerExtrinsicAt K t i i
      = -(K.p i) * kasnerScale (-(1 / 2 : ℝ)) t := by
  have h1 : kasnerScale (K.p i - 1 / 2) t * kasnerScale (-(K.p i)) t
      = kasnerScale (-(1 / 2 : ℝ)) t := by
    rw [kasnerScale_add _ _ t ht]
    congr 1
    ring
  calc kasnerSpatialMetricInv K t i i * kasnerExtrinsicAt K t i i
      = kasnerScale (-(K.p i)) t * (-(K.p i) * kasnerScale (K.p i - 1 / 2) t) := by
        simp [kasnerSpatialMetricInv, kasnerExtrinsicAt]
    _ = -(K.p i) * (kasnerScale (K.p i - 1 / 2) t * kasnerScale (-(K.p i)) t) := by ring
    _ = -(K.p i) * kasnerScale (-(1 / 2 : ℝ)) t := by rw [h1]

lemma kasner_trace_flow (K : KasnerExponents) (t : ℝ) (ht : 0 < 1 + t) :
    (∑ i : Fin 3, ∑ j : Fin 3, kasnerSpatialMetricInv K t i j * kasnerExtrinsicAt K t i j)
      = -(1 / (1 + t)) := by
  have hsum : ∀ i : Fin 3,
      (∑ j : Fin 3, kasnerSpatialMetricInv K t i j * kasnerExtrinsicAt K t i j)
        = kasnerSpatialMetricInv K t i i * kasnerExtrinsicAt K t i i := by
    intro i
    exact Finset.sum_eq_single i
      (fun j _ hji => by simp [kasnerSpatialMetricInv, kasnerExtrinsicAt, Ne.symm hji])
      (fun hi => absurd (Finset.mem_univ i) hi)
  simp only [hsum, Fin.sum_univ_three, kasner_diag_inv_extr K t ht]
  have hhalf : kasnerScale (-(1 / 2 : ℝ)) t = (1 + t)⁻¹ := by
    simp only [kasnerScale]
    rw [show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  rw [hhalf]
  have hfac : -(K.p 0) * (1 + t)⁻¹ + -(K.p 1) * (1 + t)⁻¹ + -(K.p 2) * (1 + t)⁻¹
      = -((K.p 0 + K.p 1 + K.p 2) * (1 + t)⁻¹) := by ring
  rw [hfac, K.sum_eq_one]
  ring
/-!
## C. Flow of the development

Along the Kasner development the spatial metric and the extrinsic curvature move the way the
vacuum ADM equations say they must: the metric shears against twice the extrinsic curvature
and the mixed extrinsic curvature is parallel transported by its own trace.  The shear
invariant is the square of the expansion, `K^i_j K^j_i = 1/(1+t)²`, so the anisotropy never
dilutes the expansion rate of the Kasner epoch.
-/

/-- The mixed components `K^i_j = h^{ik} K_{kj}` of the Kasner extrinsic curvature, namely
`K^i_j = -p_i/(1+t) δ^i_j`. -/
noncomputable def kasnerMixedExtrinsic (K : KasnerExponents) (t : ℝ) : Tensor2 3 :=
  fun i j => if i = j then -(K.p i) * (1 + t)⁻¹ else 0

/-- The diagonal mixed component `K^i_i = -p_i/(1+t)`. -/
lemma kasnerMixedExtrinsic_diag (K : KasnerExponents) (t : ℝ) (i : Fin 3) :
    kasnerMixedExtrinsic K t i i = -(K.p i) * (1 + t)⁻¹ := by
  simp [kasnerMixedExtrinsic]

/-- The diagonal covariant component `K_{ii} = -p_i (1+t)^{2p_i-1}`. -/
lemma kasnerExtrinsicAt_diag (K : KasnerExponents) (t : ℝ) (i : Fin 3) :
    kasnerExtrinsicAt K t i i = -(K.p i) * (1 + t) ^ (2 * K.p i - 1) := by
  simp only [kasnerExtrinsicAt]
  split_ifs with h
  · rw [kasnerScale_sub_half]
  · exact absurd trivial h

/-- The mixed components are the metric contraction of the covariant extrinsic curvature. -/
lemma kasnerMixedExtrinsic_contract (K : KasnerExponents) (t : ℝ) (ht : 0 < 1 + t)
    (i j : Fin 3) :
    kasnerMixedExtrinsic K t i j
      = ∑ k : Fin 3, kasnerSpatialMetricInv K t i k * kasnerExtrinsicAt K t k j := by
  by_cases hij : i = j
  · subst hij
    have hsum : (∑ k : Fin 3, kasnerSpatialMetricInv K t i k * kasnerExtrinsicAt K t k i)
        = kasnerSpatialMetricInv K t i i * kasnerExtrinsicAt K t i i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro k _ hki
        simp [kasnerSpatialMetricInv, kasnerExtrinsicAt, Ne.symm hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, kasner_diag_inv_extr K t ht i]
    have hhalf : kasnerScale (-(1 / 2 : ℝ)) t = (1 + t)⁻¹ := by
      simp only [kasnerScale]
      rw [show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    rw [kasnerMixedExtrinsic_diag, hhalf]
  · have hzero :
        (∑ k : Fin 3, kasnerSpatialMetricInv K t i k * kasnerExtrinsicAt K t k j) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      by_cases hik : i = k
      · subst hik
        simp [kasnerSpatialMetricInv, kasnerExtrinsicAt, hij]
      · simp [kasnerSpatialMetricInv, hik]
    rw [hzero]
    simp [kasnerMixedExtrinsic, hij]

/-- The expansion of the Kasner development is `tr K = -1/(1+t)`. -/
lemma kasner_trace_mixed (K : KasnerExponents) (t : ℝ) :
    (∑ i : Fin 3, kasnerMixedExtrinsic K t i i) = -(1 / (1 + t)) := by
  have hhalf : (1 + t)⁻¹ = 1 / (1 + t) := by ring
  rw [Fin.sum_univ_three, kasnerMixedExtrinsic_diag, kasnerMixedExtrinsic_diag,
    kasnerMixedExtrinsic_diag, hhalf]
  have hfac : -(K.p 0) * (1 / (1 + t)) + -(K.p 1) * (1 / (1 + t))
      + -(K.p 2) * (1 / (1 + t))
      = -((K.p 0 + K.p 1 + K.p 2) * (1 / (1 + t))) := by ring
  rw [hfac, K.sum_eq_one]
  ring

/-- The derivative of a Kasner scale factor: `∂ₜ(1+t)^{2p} = 2p (1+t)^{2p-1}`. -/
lemma kasnerScale_hasDerivAt (p : ℝ) (t : ℝ) (ht : 0 < 1 + t) :
    HasDerivAt (fun s : ℝ => kasnerScale p s) (2 * p * (1 + t) ^ (2 * p - 1)) t := by
  have hbase : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
    simpa [add_comm] using (hasDerivAt_id t).const_add (1 : ℝ)
  have h := hbase.rpow_const (p := 2 * p) (Or.inl (ne_of_gt ht))
  simpa [kasnerScale] using h

/-- The derivative of the inverse scale `(1+t)⁻¹`. -/
lemma kasner_inv_hasDerivAt (t : ℝ) (ht : 0 < 1 + t) :
    HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-((1 + t)⁻¹ * (1 + t)⁻¹)) t := by
  have hbase : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
    simpa [add_comm] using (hasDerivAt_id t).const_add (1 : ℝ)
  have hinv := hbase.inv (ne_of_gt ht)
  have hval : -1 / (1 + t) ^ 2 = -((1 + t)⁻¹ * (1 + t)⁻¹) := by
    rw [div_eq_mul_inv, pow_two, mul_inv]
    ring
  rw [hval] at hinv
  exact hinv

/-- Coordinate derivative of the Kasner spatial metric. -/
lemma kasnerSpatialMetric_hasDerivAt (K : KasnerExponents) (t : ℝ) (ht : 0 < 1 + t)
    (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => kasnerSpatialMetric K s i j)
      (if i = j then 2 * K.p i * (1 + t) ^ (2 * K.p i - 1) else 0) t := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun s : ℝ => kasnerSpatialMetric K s i i)
        = fun s => kasnerScale (K.p i) s := by
      funext s
      simp [kasnerSpatialMetric]
    rw [hfun]
    simpa using kasnerScale_hasDerivAt (K.p i) t ht
  · have hfun : (fun s : ℝ => kasnerSpatialMetric K s i j) = fun _ => (0 : ℝ) := by
      funext s
      simp [kasnerSpatialMetric, hij]
    rw [hfun]
    simpa [hij] using hasDerivAt_const (x := t) (c := (0 : ℝ))

/-- **The metric flows against the extrinsic curvature.**  Along the Kasner development
`∂ₜ h_{ij} = -2 K_{ij}`, the metric half of the vacuum ADM equations. -/
lemma kasner_metric_flow (K : KasnerExponents) (t : ℝ) (ht : 0 < 1 + t) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => kasnerSpatialMetric K s i j)
      (-2 * kasnerExtrinsicAt K t i j) t := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun s : ℝ => kasnerSpatialMetric K s i i)
        = fun s => kasnerScale (K.p i) s := by
      funext s
      simp [kasnerSpatialMetric]
    rw [hfun, kasnerExtrinsicAt_diag]
    have hval : -2 * (-(K.p i) * (1 + t) ^ (2 * K.p i - 1))
        = 2 * K.p i * (1 + t) ^ (2 * K.p i - 1) := by ring
    rw [hval]
    exact kasnerScale_hasDerivAt (K.p i) t ht
  · have hfun : (fun s : ℝ => kasnerSpatialMetric K s i j) = fun _ => (0 : ℝ) := by
      funext s
      simp [kasnerSpatialMetric, hij]
    have hval : (-2 : ℝ) * kasnerExtrinsicAt K t i j = 0 := by
      simp [kasnerExtrinsicAt, hij]
    rw [hfun, hval]
    simpa using hasDerivAt_const (x := t) (c := (0 : ℝ))

/-- Coordinate derivative of the mixed extrinsic curvature. -/
lemma kasner_mixed_hasDerivAt (K : KasnerExponents) (t : ℝ) (ht : 0 < 1 + t)
    (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => kasnerMixedExtrinsic K s i j)
      ((∑ k : Fin 3, kasnerMixedExtrinsic K t k k) * kasnerMixedExtrinsic K t i j) t := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun s : ℝ => kasnerMixedExtrinsic K s i i)
        = fun s => -(K.p i) * (1 + s)⁻¹ := by
      funext s
      simp [kasnerMixedExtrinsic]
    rw [hfun, kasner_trace_mixed K t, kasnerMixedExtrinsic_diag K t i]
    have hval : -(1 / (1 + t)) * (-(K.p i) * (1 + t)⁻¹)
        = -(K.p i) * -((1 + t)⁻¹ * (1 + t)⁻¹) := by ring
    rw [hval]
    exact (kasner_inv_hasDerivAt t ht).const_mul (-(K.p i))
  · have hfun : (fun s : ℝ => kasnerMixedExtrinsic K s i j) = fun _ => (0 : ℝ) := by
      funext s
      simp [kasnerMixedExtrinsic, hij]
    have hval :
        (∑ k : Fin 3, kasnerMixedExtrinsic K t k k) * kasnerMixedExtrinsic K t i j = 0 := by
      simp [kasnerMixedExtrinsic, hij]
    rw [hfun, hval]
    simpa using hasDerivAt_const (x := t) (c := (0 : ℝ))

/-- **The mixed extrinsic curvature flows along its own trace.**  Along the Kasner
development `∂ₜ K^i_j = (tr K) K^i_j`, the extrinsic half of the vacuum ADM equations. -/
lemma kasner_mixed_flow (K : KasnerExponents) (t : ℝ) (ht : 0 < 1 + t) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => kasnerMixedExtrinsic K s i j)
      ((-(1 / (1 + t))) * kasnerMixedExtrinsic K t i j) t := by
  rw [← kasner_trace_mixed K t]
  exact kasner_mixed_hasDerivAt K t ht i j

/-- Each mixed component squares to `p_i²` times the inverse scale squared. -/
lemma kasnerMixedExtrinsic_sq_diag (K : KasnerExponents) (t : ℝ) (i j : Fin 3) :
    kasnerMixedExtrinsic K t i j * kasnerMixedExtrinsic K t j i
      = if i = j then K.p i ^ 2 * ((1 + t)⁻¹ * (1 + t)⁻¹) else 0 := by
  by_cases hij : i = j
  · subst hij
    have h : kasnerMixedExtrinsic K t i i * kasnerMixedExtrinsic K t i i
        = K.p i ^ 2 * ((1 + t)⁻¹ * (1 + t)⁻¹) := by
      rw [kasnerMixedExtrinsic_diag]
      ring
    simpa using h
  · simp [kasnerMixedExtrinsic, hij]

/-- **The shear invariant equals the squared expansion.**  The Kasner development has
`K^i_j K^j_i = 1/(1+t)²`, which is `(tr K)²`: the anisotropy never changes the rate at
which the invariants of the extrinsic curvature decay. -/
lemma kasner_mixed_sq_flow (K : KasnerExponents) (t : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, kasnerMixedExtrinsic K t i j * kasnerMixedExtrinsic K t j i)
      = (1 + t)⁻¹ * (1 + t)⁻¹ := by
  have hsq : K.p 0 ^ 2 + K.p 1 ^ 2 + K.p 2 ^ 2 = 1 := K.sq_sum_eq_one
  have hkey : K.p 0 ^ 2 * ((1 + t)⁻¹ * (1 + t)⁻¹) + K.p 1 ^ 2 * ((1 + t)⁻¹ * (1 + t)⁻¹)
      + K.p 2 ^ 2 * ((1 + t)⁻¹ * (1 + t)⁻¹)
      = (K.p 0 ^ 2 + K.p 1 ^ 2 + K.p 2 ^ 2) * ((1 + t)⁻¹ * (1 + t)⁻¹) := by ring
  simp [kasnerMixedExtrinsic_sq_diag, Fin.sum_univ_three]
  rw [hkey, hsq, one_mul]


end GeneralRelativity.InitialData
