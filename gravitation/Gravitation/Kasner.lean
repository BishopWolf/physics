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

## iii. Table of contents

- A. Anisotropic constraint data
- B. The Kasner flow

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


end GeneralRelativity.InitialData
