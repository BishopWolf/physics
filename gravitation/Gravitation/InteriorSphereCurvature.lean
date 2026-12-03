/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.InteriorSphereConnection

/-!

# The Ricci tensor of the constant-density interior

## i. Overview

The curvature of the interior is contracted from the connection of
`Gravitation.InteriorSphereConnection`.  This file records the coordinate
derivative of a symbol, the Ricci tensor built from it, and the six mixed
components, which vanish because the interior is spherically symmetric and
static: the source is diagonal.

## ii. Key results

* `interiorSphereChristoffelDeriv` : the derivative of a symbol in a coordinate
  direction.
* `interiorSphereRicci` : the Ricci tensor `R_{jk}`.
* `interiorSphereRicci_tr` and the rest : the six mixed components vanish.

## iii. Table of contents

- A. The derivative of a symbol
- B. The Ricci tensor
  - B.1. The contraction
  - B.2. The mixed components vanish

## iv. References

* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of
  Fluid*, Phys. Rev. 55 (1939), 364-373. [ref: Tolman1939, pp. 364-373]

-/

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix

/-! ## A. The derivative of a symbol -/

lemma deriv_interiorSphereChristoffel_ph_rph_th (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ 3 1 3) θ = 0 := by
  have hopen : IsOpen {y : ℝ | Real.sin y ≠ 0} :=
    isOpen_ne.preimage Real.continuous_sin
  have he : (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ 3 1 3)
      =ᶠ[nhds θ] fun s => 1 / r := by
    filter_upwards [hopen.mem_nhds hsin] with s hs
    rw [interiorSphereChristoffel_ph_rph Rc Ra t r s φ hr hs]
  rw [he.deriv_eq]
  simp

/-- `Γᵗᵣₜ = A'/A` does not depend on `θ` either, so its `θ`-derivative vanishes. -/
lemma deriv_interiorSphereChristoffel_t_rt_th (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ 0 1 0) θ = 0 := by
  have he : (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ 0 1 0)
      =ᶠ[nhds θ] fun _ => r / (2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)
          * interiorSphereLapseCoefficient Rc Ra r) := by
    filter_upwards with s
    rw [interiorSphereChristoffel_symm Rc Ra t r s φ 0 1 0,
      interiorSphereChristoffel_t_tr Rc Ra t r s φ hRc h hA]
  rw [he.deriv_eq]
  simp

/-! ## B. The Ricci tensor -/

/-! ### B.1. The contraction -/

/-- The derivative of a Christoffel symbol in the direction of the coordinate
numbered `n`, at the point `(t, r, θ, φ)`. -/
noncomputable def interiorSphereChristoffelDeriv (Rc Ra t r θ φ : ℝ) (n i j k : Fin 4) : ℝ :=
  if n = 1 then deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ i j k) r
  else if n = 2 then deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ i j k) θ
  else 0

/-- The Ricci tensor of the interior metric,
`R_{jk} = ∂_m Γ^m_{jk} - ∂_k Γ^m_{jm} + Γ^m_{mn} Γ^n_{jk} - Γ^n_{jm} Γ^m_{kn}`. -/
noncomputable def interiorSphereRicci (Rc Ra t r θ φ : ℝ) (j k : Fin 4) : ℝ :=
  Finset.univ.sum (fun m : Fin 4 => interiorSphereChristoffelDeriv Rc Ra t r θ φ m m j k)
    - Finset.univ.sum (fun m : Fin 4 => interiorSphereChristoffelDeriv Rc Ra t r θ φ k m j m)
    + Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
          interiorSphereChristoffel Rc Ra t r θ φ m m n
            * interiorSphereChristoffel Rc Ra t r θ φ n j k))
    - Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
          interiorSphereChristoffel Rc Ra t r θ φ n j m
            * interiorSphereChristoffel Rc Ra t r θ φ m k n))

/-! ### B.2. The mixed components vanish -/

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option linter.unnecessarySeqFocus false in
/-- The `(0, 1)` component of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma interiorSphereRicci_tr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 0 1 = 0 := by
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv,
    interiorSphereChristoffel_symm, deriv_interiorSphereChristoffel_ph_rph_th,
    deriv_interiorSphereChristoffel_t_rt_th, interiorSphereChristoffel_0_02,
    interiorSphereChristoffel_0_03, interiorSphereChristoffel_0_11,
    interiorSphereChristoffel_0_12, interiorSphereChristoffel_0_13,
    interiorSphereChristoffel_0_21, interiorSphereChristoffel_0_23,
    interiorSphereChristoffel_0_30, interiorSphereChristoffel_0_31,
    interiorSphereChristoffel_0_32, interiorSphereChristoffel_0_33,
    interiorSphereChristoffel_1_01, interiorSphereChristoffel_1_02,
    interiorSphereChristoffel_1_03, interiorSphereChristoffel_1_10,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_1_13,
    interiorSphereChristoffel_1_20, interiorSphereChristoffel_1_23,
    interiorSphereChristoffel_1_30, interiorSphereChristoffel_1_31,
    interiorSphereChristoffel_1_32, interiorSphereChristoffel_2_00,
    interiorSphereChristoffel_2_01, interiorSphereChristoffel_2_02,
    interiorSphereChristoffel_2_03, interiorSphereChristoffel_2_10,
    interiorSphereChristoffel_2_11, interiorSphereChristoffel_2_13,
    interiorSphereChristoffel_2_20, interiorSphereChristoffel_2_30,
    interiorSphereChristoffel_2_31, interiorSphereChristoffel_2_32,
    interiorSphereChristoffel_3_00, interiorSphereChristoffel_3_01,
    interiorSphereChristoffel_3_02, interiorSphereChristoffel_3_03,
    interiorSphereChristoffel_3_10, interiorSphereChristoffel_3_11,
    interiorSphereChristoffel_3_12, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, interiorSphereChristoffel_3_30,
    interiorSphereChristoffel_ph_phph, interiorSphereChristoffel_ph_rph,
    interiorSphereChristoffel_ph_thph, interiorSphereChristoffel_ph_thth,
    interiorSphereChristoffel_r_phph, interiorSphereChristoffel_r_rr,
    interiorSphereChristoffel_r_thr, interiorSphereChristoffel_r_thth,
    interiorSphereChristoffel_r_tt, interiorSphereChristoffel_t_tht,
    interiorSphereChristoffel_t_thth, interiorSphereChristoffel_t_tr,
    interiorSphereChristoffel_t_tt, interiorSphereChristoffel_th_phph,
    interiorSphereChristoffel_th_rth, interiorSphereChristoffel_th_thph,
    interiorSphereChristoffel_th_thth, hRc, hr, h, hA, hsin] <;> ring

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option linter.unnecessarySeqFocus false in
/-- The `(0, 2)` component of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma interiorSphereRicci_tth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 0 2 = 0 := by
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv,
    interiorSphereChristoffel_symm, deriv_interiorSphereChristoffel_ph_rph_th,
    deriv_interiorSphereChristoffel_t_rt_th, interiorSphereChristoffel_0_02,
    interiorSphereChristoffel_0_03, interiorSphereChristoffel_0_11,
    interiorSphereChristoffel_0_12, interiorSphereChristoffel_0_13,
    interiorSphereChristoffel_0_21, interiorSphereChristoffel_0_23,
    interiorSphereChristoffel_0_30, interiorSphereChristoffel_0_31,
    interiorSphereChristoffel_0_32, interiorSphereChristoffel_0_33,
    interiorSphereChristoffel_1_01, interiorSphereChristoffel_1_02,
    interiorSphereChristoffel_1_03, interiorSphereChristoffel_1_10,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_1_13,
    interiorSphereChristoffel_1_20, interiorSphereChristoffel_1_23,
    interiorSphereChristoffel_1_30, interiorSphereChristoffel_1_31,
    interiorSphereChristoffel_1_32, interiorSphereChristoffel_2_00,
    interiorSphereChristoffel_2_01, interiorSphereChristoffel_2_02,
    interiorSphereChristoffel_2_03, interiorSphereChristoffel_2_10,
    interiorSphereChristoffel_2_11, interiorSphereChristoffel_2_13,
    interiorSphereChristoffel_2_20, interiorSphereChristoffel_2_30,
    interiorSphereChristoffel_2_31, interiorSphereChristoffel_2_32,
    interiorSphereChristoffel_3_00, interiorSphereChristoffel_3_01,
    interiorSphereChristoffel_3_02, interiorSphereChristoffel_3_03,
    interiorSphereChristoffel_3_10, interiorSphereChristoffel_3_11,
    interiorSphereChristoffel_3_12, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, interiorSphereChristoffel_3_30,
    interiorSphereChristoffel_ph_phph, interiorSphereChristoffel_ph_rph,
    interiorSphereChristoffel_ph_thph, interiorSphereChristoffel_ph_thth,
    interiorSphereChristoffel_r_phph, interiorSphereChristoffel_r_rr,
    interiorSphereChristoffel_r_thr, interiorSphereChristoffel_r_thth,
    interiorSphereChristoffel_r_tt, interiorSphereChristoffel_t_tht,
    interiorSphereChristoffel_t_thth, interiorSphereChristoffel_t_tr,
    interiorSphereChristoffel_t_tt, interiorSphereChristoffel_th_phph,
    interiorSphereChristoffel_th_rth, interiorSphereChristoffel_th_thph,
    interiorSphereChristoffel_th_thth, hRc, hr, h, hA, hsin] <;> ring

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option linter.unnecessarySeqFocus false in
/-- The `(0, 3)` component of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma interiorSphereRicci_tph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 0 3 = 0 := by
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv,
    interiorSphereChristoffel_symm, deriv_interiorSphereChristoffel_ph_rph_th,
    deriv_interiorSphereChristoffel_t_rt_th, interiorSphereChristoffel_0_02,
    interiorSphereChristoffel_0_03, interiorSphereChristoffel_0_11,
    interiorSphereChristoffel_0_12, interiorSphereChristoffel_0_13,
    interiorSphereChristoffel_0_21, interiorSphereChristoffel_0_23,
    interiorSphereChristoffel_0_30, interiorSphereChristoffel_0_31,
    interiorSphereChristoffel_0_32, interiorSphereChristoffel_0_33,
    interiorSphereChristoffel_1_01, interiorSphereChristoffel_1_02,
    interiorSphereChristoffel_1_03, interiorSphereChristoffel_1_10,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_1_13,
    interiorSphereChristoffel_1_20, interiorSphereChristoffel_1_23,
    interiorSphereChristoffel_1_30, interiorSphereChristoffel_1_31,
    interiorSphereChristoffel_1_32, interiorSphereChristoffel_2_00,
    interiorSphereChristoffel_2_01, interiorSphereChristoffel_2_02,
    interiorSphereChristoffel_2_03, interiorSphereChristoffel_2_10,
    interiorSphereChristoffel_2_11, interiorSphereChristoffel_2_13,
    interiorSphereChristoffel_2_20, interiorSphereChristoffel_2_30,
    interiorSphereChristoffel_2_31, interiorSphereChristoffel_2_32,
    interiorSphereChristoffel_3_00, interiorSphereChristoffel_3_01,
    interiorSphereChristoffel_3_02, interiorSphereChristoffel_3_03,
    interiorSphereChristoffel_3_10, interiorSphereChristoffel_3_11,
    interiorSphereChristoffel_3_12, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, interiorSphereChristoffel_3_30,
    interiorSphereChristoffel_ph_phph, interiorSphereChristoffel_ph_rph,
    interiorSphereChristoffel_ph_thph, interiorSphereChristoffel_ph_thth,
    interiorSphereChristoffel_r_phph, interiorSphereChristoffel_r_rr,
    interiorSphereChristoffel_r_thr, interiorSphereChristoffel_r_thth,
    interiorSphereChristoffel_r_tt, interiorSphereChristoffel_t_tht,
    interiorSphereChristoffel_t_thth, interiorSphereChristoffel_t_tr,
    interiorSphereChristoffel_t_tt, interiorSphereChristoffel_th_phph,
    interiorSphereChristoffel_th_rth, interiorSphereChristoffel_th_thph,
    interiorSphereChristoffel_th_thth, hRc, hr, h, hA, hsin] <;> ring

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option linter.unnecessarySeqFocus false in
/-- The `(1, 2)` component of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma interiorSphereRicci_rth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 1 2 = 0 := by
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv,
    interiorSphereChristoffel_symm, deriv_interiorSphereChristoffel_ph_rph_th,
    deriv_interiorSphereChristoffel_t_rt_th, interiorSphereChristoffel_0_02,
    interiorSphereChristoffel_0_03, interiorSphereChristoffel_0_11,
    interiorSphereChristoffel_0_12, interiorSphereChristoffel_0_13,
    interiorSphereChristoffel_0_21, interiorSphereChristoffel_0_23,
    interiorSphereChristoffel_0_30, interiorSphereChristoffel_0_31,
    interiorSphereChristoffel_0_32, interiorSphereChristoffel_0_33,
    interiorSphereChristoffel_1_01, interiorSphereChristoffel_1_02,
    interiorSphereChristoffel_1_03, interiorSphereChristoffel_1_10,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_1_13,
    interiorSphereChristoffel_1_20, interiorSphereChristoffel_1_23,
    interiorSphereChristoffel_1_30, interiorSphereChristoffel_1_31,
    interiorSphereChristoffel_1_32, interiorSphereChristoffel_2_00,
    interiorSphereChristoffel_2_01, interiorSphereChristoffel_2_02,
    interiorSphereChristoffel_2_03, interiorSphereChristoffel_2_10,
    interiorSphereChristoffel_2_11, interiorSphereChristoffel_2_13,
    interiorSphereChristoffel_2_20, interiorSphereChristoffel_2_30,
    interiorSphereChristoffel_2_31, interiorSphereChristoffel_2_32,
    interiorSphereChristoffel_3_00, interiorSphereChristoffel_3_01,
    interiorSphereChristoffel_3_02, interiorSphereChristoffel_3_03,
    interiorSphereChristoffel_3_10, interiorSphereChristoffel_3_11,
    interiorSphereChristoffel_3_12, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, interiorSphereChristoffel_3_30,
    interiorSphereChristoffel_ph_phph, interiorSphereChristoffel_ph_rph,
    interiorSphereChristoffel_ph_thph, interiorSphereChristoffel_ph_thth,
    interiorSphereChristoffel_r_phph, interiorSphereChristoffel_r_rr,
    interiorSphereChristoffel_r_thr, interiorSphereChristoffel_r_thth,
    interiorSphereChristoffel_r_tt, interiorSphereChristoffel_t_tht,
    interiorSphereChristoffel_t_thth, interiorSphereChristoffel_t_tr,
    interiorSphereChristoffel_t_tt, interiorSphereChristoffel_th_phph,
    interiorSphereChristoffel_th_rth, interiorSphereChristoffel_th_thph,
    interiorSphereChristoffel_th_thth, hRc, hr, h, hA, hsin] <;> ring

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option linter.unnecessarySeqFocus false in
/-- The `(1, 3)` component of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma interiorSphereRicci_rph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 1 3 = 0 := by
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv,
    interiorSphereChristoffel_symm, deriv_interiorSphereChristoffel_ph_rph_th,
    deriv_interiorSphereChristoffel_t_rt_th, interiorSphereChristoffel_0_02,
    interiorSphereChristoffel_0_03, interiorSphereChristoffel_0_11,
    interiorSphereChristoffel_0_12, interiorSphereChristoffel_0_13,
    interiorSphereChristoffel_0_21, interiorSphereChristoffel_0_23,
    interiorSphereChristoffel_0_30, interiorSphereChristoffel_0_31,
    interiorSphereChristoffel_0_32, interiorSphereChristoffel_0_33,
    interiorSphereChristoffel_1_01, interiorSphereChristoffel_1_02,
    interiorSphereChristoffel_1_03, interiorSphereChristoffel_1_10,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_1_13,
    interiorSphereChristoffel_1_20, interiorSphereChristoffel_1_23,
    interiorSphereChristoffel_1_30, interiorSphereChristoffel_1_31,
    interiorSphereChristoffel_1_32, interiorSphereChristoffel_2_00,
    interiorSphereChristoffel_2_01, interiorSphereChristoffel_2_02,
    interiorSphereChristoffel_2_03, interiorSphereChristoffel_2_10,
    interiorSphereChristoffel_2_11, interiorSphereChristoffel_2_13,
    interiorSphereChristoffel_2_20, interiorSphereChristoffel_2_30,
    interiorSphereChristoffel_2_31, interiorSphereChristoffel_2_32,
    interiorSphereChristoffel_3_00, interiorSphereChristoffel_3_01,
    interiorSphereChristoffel_3_02, interiorSphereChristoffel_3_03,
    interiorSphereChristoffel_3_10, interiorSphereChristoffel_3_11,
    interiorSphereChristoffel_3_12, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, interiorSphereChristoffel_3_30,
    interiorSphereChristoffel_ph_phph, interiorSphereChristoffel_ph_rph,
    interiorSphereChristoffel_ph_thph, interiorSphereChristoffel_ph_thth,
    interiorSphereChristoffel_r_phph, interiorSphereChristoffel_r_rr,
    interiorSphereChristoffel_r_thr, interiorSphereChristoffel_r_thth,
    interiorSphereChristoffel_r_tt, interiorSphereChristoffel_t_tht,
    interiorSphereChristoffel_t_thth, interiorSphereChristoffel_t_tr,
    interiorSphereChristoffel_t_tt, interiorSphereChristoffel_th_phph,
    interiorSphereChristoffel_th_rth, interiorSphereChristoffel_th_thph,
    interiorSphereChristoffel_th_thth, hRc, hr, h, hA, hsin] <;> ring

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option linter.unnecessarySeqFocus false in
/-- The `(2, 3)` component of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma interiorSphereRicci_thph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 2 3 = 0 := by
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv,
    interiorSphereChristoffel_symm, deriv_interiorSphereChristoffel_ph_rph_th,
    deriv_interiorSphereChristoffel_t_rt_th, interiorSphereChristoffel_0_02,
    interiorSphereChristoffel_0_03, interiorSphereChristoffel_0_11,
    interiorSphereChristoffel_0_12, interiorSphereChristoffel_0_13,
    interiorSphereChristoffel_0_21, interiorSphereChristoffel_0_23,
    interiorSphereChristoffel_0_30, interiorSphereChristoffel_0_31,
    interiorSphereChristoffel_0_32, interiorSphereChristoffel_0_33,
    interiorSphereChristoffel_1_01, interiorSphereChristoffel_1_02,
    interiorSphereChristoffel_1_03, interiorSphereChristoffel_1_10,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_1_13,
    interiorSphereChristoffel_1_20, interiorSphereChristoffel_1_23,
    interiorSphereChristoffel_1_30, interiorSphereChristoffel_1_31,
    interiorSphereChristoffel_1_32, interiorSphereChristoffel_2_00,
    interiorSphereChristoffel_2_01, interiorSphereChristoffel_2_02,
    interiorSphereChristoffel_2_03, interiorSphereChristoffel_2_10,
    interiorSphereChristoffel_2_11, interiorSphereChristoffel_2_13,
    interiorSphereChristoffel_2_20, interiorSphereChristoffel_2_30,
    interiorSphereChristoffel_2_31, interiorSphereChristoffel_2_32,
    interiorSphereChristoffel_3_00, interiorSphereChristoffel_3_01,
    interiorSphereChristoffel_3_02, interiorSphereChristoffel_3_03,
    interiorSphereChristoffel_3_10, interiorSphereChristoffel_3_11,
    interiorSphereChristoffel_3_12, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, interiorSphereChristoffel_3_30,
    interiorSphereChristoffel_ph_phph, interiorSphereChristoffel_ph_rph,
    interiorSphereChristoffel_ph_thph, interiorSphereChristoffel_ph_thth,
    interiorSphereChristoffel_r_phph, interiorSphereChristoffel_r_rr,
    interiorSphereChristoffel_r_thr, interiorSphereChristoffel_r_thth,
    interiorSphereChristoffel_r_tt, interiorSphereChristoffel_t_tht,
    interiorSphereChristoffel_t_thth, interiorSphereChristoffel_t_tr,
    interiorSphereChristoffel_t_tt, interiorSphereChristoffel_th_phph,
    interiorSphereChristoffel_th_rth, interiorSphereChristoffel_th_thph,
    interiorSphereChristoffel_th_thth, hRc, hr, h, hA, hsin] <;> ring

end GeneralRelativity.InitialData
