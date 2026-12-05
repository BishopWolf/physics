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
derivative of a symbol, the Ricci tensor built from it, the six mixed
components, which vanish because the interior is spherically symmetric and
static, and the four diagonal values, which need the differentiated symbols and
the first two derivatives of the lapse coefficient.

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

-- The proofs below are ported from the self-contained file in `Solutions/`, where
-- the same argument needs a few more simp lemmas than each step consumes.
set_option linter.unusedSimpArgs false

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

/-- `Γφθφ = cot θ` carries no `r`, so its `r`-derivative vanishes. -/
lemma deriv_interiorSphereChristoffel_ph_thph_r (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 3 2 3) r = 0 := by
  have he : (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 3 2 3)
      =ᶠ[nhds r] fun _ => Real.cos θ / Real.sin θ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    rw [interiorSphereChristoffel_ph_thph Rc Ra t s θ φ hs hsin]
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

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- Off the diagonal the Ricci tensor vanishes: the interior is static and
spherically symmetric, so every mixed component cancels, in either order. -/
lemma interiorSphereRicci_eq_zero (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    interiorSphereRicci Rc Ra t r θ φ i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv,
    interiorSphereChristoffel_symm, deriv_interiorSphereChristoffel_ph_rph_th,
      deriv_interiorSphereChristoffel_ph_thph_r,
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
    interiorSphereChristoffel_th_thth, hRc, hr, h, hA, hsin] <;> ring)

/-! ## C. The derivatives of the lapse coefficient -/

/-- `A'`, the derivative of the lapse coefficient in `r`. -/
noncomputable def interiorSphereLapseCoefficientDeriv (Rc r : ℝ) : ℝ := r /
  (2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r))

/-- `A''`, the second derivative of the lapse coefficient in `r`. -/
noncomputable def interiorSphereLapseCoefficientSecond (Rc r : ℝ) : ℝ :=
  (1 / (2 * Rc ^ 2)) * (1 / Real.sqrt (interiorSphereLapse Rc r)
    + r ^ 2 / (Rc ^ 2 * interiorSphereLapse Rc r * Real.sqrt (interiorSphereLapse Rc r)))

/-- The lapse coefficient differentiates to `A'`. -/
lemma hasDerivAt_interiorSphereLapseCoefficient' (Rc Ra r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    HasDerivAt (interiorSphereLapseCoefficient Rc Ra)
      (interiorSphereLapseCoefficientDeriv Rc r) r := by
  have hd := hasDerivAt_interiorSphereLapseCoefficient Rc Ra r hRc h
  convert hd using 1
  simp [interiorSphereLapseCoefficientDeriv]
  ring

/-- `A'` differentiates to `A''`. -/
lemma hasDerivAt_interiorSphereLapseCoefficientDeriv (Rc r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    HasDerivAt (interiorSphereLapseCoefficientDeriv Rc)
      (interiorSphereLapseCoefficientSecond Rc r) r := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have h_a : HasDerivAt (fun s : ℝ => 2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc s))
      (2 * Rc ^ 2 * (-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)))) r :=
    (hasDerivAt_sqrt_interiorSphereLapse Rc r hRc h).const_mul (2 * Rc ^ 2)
  have hg0 : 2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hRc)) hs0
  have hq := (hasDerivAt_id r).div h_a hg0
  convert hq using 1
  · funext s
    simp [interiorSphereLapseCoefficientDeriv]
  · simp only [interiorSphereLapseCoefficientSecond]
    field_simp
    simp only [id_eq]
    rw [Real.sq_sqrt (le_of_lt h)]
    ring

/-- The combination of `A''` and `A'` that `R_rr` produces is a single term. -/
lemma interiorSphereLapseCoefficientSecond_sub (Rc r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    interiorSphereLapseCoefficientSecond Rc r - r * interiorSphereLapseCoefficientDeriv Rc
      r / (Rc ^ 2 * interiorSphereLapse Rc r)
      = 1 / (2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)) := by
  simp only [interiorSphereLapseCoefficientSecond, interiorSphereLapseCoefficientDeriv]
  field_simp
  ring

/-! ## D. The symbols in differentiated form -/

/-- `Γᵗₜᵣ = A'/A` in terms of `A'`. -/
lemma interiorSphereChristoffel_t_tr' (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 0 1 = interiorSphereLapseCoefficientDeriv Rc
      r / interiorSphereLapseCoefficient Rc Ra r := by
  rw [interiorSphereChristoffel_t_tr Rc Ra t r θ φ hRc h hA]
  simp only [interiorSphereLapseCoefficientDeriv]
  field_simp

/-- `Γʳₜₜ` in the form `r √a A/(2Rc²)`, which is what differentiates cleanly. -/
lemma interiorSphereChristoffel_r_tt' (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 0 0
      = r * Real.sqrt (interiorSphereLapse Rc r) * interiorSphereLapseCoefficient Rc Ra r /
        (2 * Rc ^ 2) := by
  rw [interiorSphereChristoffel_r_tt Rc Ra t r θ φ hRc h]
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have hs : Real.sqrt (interiorSphereLapse Rc r) ^ 2 = interiorSphereLapse Rc r :=
    Real.sq_sqrt (le_of_lt h)
  field_simp
  ring_nf
  rw [hs]
  ring

/-- `Γᵗᵣₜ = A'/A`, the mirror image. -/
lemma interiorSphereChristoffel_t_rt' (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 1 0 = interiorSphereLapseCoefficientDeriv Rc
      r / interiorSphereLapseCoefficient Rc Ra r := by
  rw [interiorSphereChristoffel_symm Rc Ra t r θ φ 0 1 0]
  exact interiorSphereChristoffel_t_tr' Rc Ra t r θ φ hRc h hA

/-- The `r`-derivative of `Γʳₜₜ`, in the differentiated form. -/
lemma deriv_interiorSphereChristoffel_r_tt' (Rc Ra r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    deriv (fun s : ℝ =>
        s * Real.sqrt (interiorSphereLapse Rc s) * interiorSphereLapseCoefficient Rc Ra s / (2 * Rc ^ 2)) r
      = (Real.sqrt (interiorSphereLapse Rc r) * interiorSphereLapseCoefficient Rc Ra r
          - r ^ 2 * interiorSphereLapseCoefficient Rc Ra r /
            (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r))
          + r ^ 2 / (2 * Rc ^ 2)) / (2 * Rc ^ 2) := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have h1 := (hasDerivAt_id r).mul (hasDerivAt_sqrt_interiorSphereLapse Rc r hRc h)
  have h2 := h1.mul (hasDerivAt_interiorSphereLapseCoefficient Rc Ra r hRc h)
  have h3 : HasDerivAt
      (fun s : ℝ => s * Real.sqrt (interiorSphereLapse Rc s) * interiorSphereLapseCoefficient Rc Ra s / (2 * Rc ^ 2))
      (((1 * Real.sqrt (interiorSphereLapse Rc r) + r * (-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r))))
          * interiorSphereLapseCoefficient Rc Ra r
        + r * Real.sqrt (interiorSphereLapse Rc r) *
            (0 - 1 / 2 * (-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)))))
        / (2 * Rc ^ 2)) r := by
    simpa using h2.div_const (2 * Rc ^ 2)
  rw [h3.deriv]
  field_simp
  ring

/-- The radial derivative of `Γᵗᵣₜ`, which is `(A'/A)' = A''/A - (A'/A)²`. -/
lemma deriv_interiorSphereChristoffel_t_rt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 0 1 0) r
      = interiorSphereLapseCoefficientSecond Rc r / interiorSphereLapseCoefficient Rc Ra r
        -
          (interiorSphereLapseCoefficientDeriv Rc r / interiorSphereLapseCoefficient Rc Ra r)
          ^ 2 := by
  have hcont : Continuous (fun s : ℝ => interiorSphereLapse Rc s) := by
    unfold interiorSphereLapse
    fun_prop
  have hopen : IsOpen {s : ℝ | 0 < interiorSphereLapse Rc s} := isOpen_lt continuous_const hcont
  have hcontA : Continuous (fun s : ℝ => interiorSphereLapseCoefficient Rc Ra s) := by
    unfold interiorSphereLapseCoefficient
    fun_prop
  have hopenA : IsOpen {s : ℝ | interiorSphereLapseCoefficient Rc Ra s ≠ 0} :=
    isOpen_ne.preimage hcontA
  have hfun : (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 0 1 0) =ᶠ[nhds r]
      fun s => interiorSphereLapseCoefficientDeriv Rc s / interiorSphereLapseCoefficient Rc
        Ra s := by
    filter_upwards [hopen.mem_nhds h, hopenA.mem_nhds hA] with s hs hsA
    exact interiorSphereChristoffel_t_rt' Rc Ra t s θ φ hRc hs hsA
  rw [hfun.deriv_eq]
  have hd := (hasDerivAt_interiorSphereLapseCoefficientDeriv Rc r hRc h).div
    (hasDerivAt_interiorSphereLapseCoefficient' Rc Ra r hRc h) hA
  have hd' : deriv
    (fun s : ℝ => interiorSphereLapseCoefficientDeriv Rc s / interiorSphereLapseCoefficient Rc Ra s)
    r
      = (interiorSphereLapseCoefficientSecond Rc r * interiorSphereLapseCoefficient Rc Ra r
          - interiorSphereLapseCoefficientDeriv Rc r * interiorSphereLapseCoefficientDeriv Rc r) / interiorSphereLapseCoefficient Rc Ra r ^ 2 :=
    hd.deriv
  rw [hd']
  field_simp

/-- The radial derivative of `Γʳᵣᵣ`. -/
lemma deriv_interiorSphereChristoffel_r_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 1 1 1) r
      = (1 + r ^ 2 / Rc ^ 2) / (Rc ^ 2 * interiorSphereLapse Rc r ^ 2) := by
  have hne : interiorSphereLapse Rc r ≠ 0 := ne_of_gt h
  have hcont : Continuous (fun s : ℝ => interiorSphereLapse Rc s) := by
    unfold interiorSphereLapse
    fun_prop
  have hopen : IsOpen {s : ℝ | 0 < interiorSphereLapse Rc s} := isOpen_lt continuous_const hcont
  have hfun : (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 1 1 1) =ᶠ[nhds r]
      fun s => s / (Rc ^ 2 * interiorSphereLapse Rc s) := by
    filter_upwards [hopen.mem_nhds h] with s hs
    rw [interiorSphereChristoffel_r_rr Rc Ra t s θ φ hRc hs]
  rw [hfun.deriv_eq]
  have hg : HasDerivAt (fun s : ℝ => Rc ^ 2 * interiorSphereLapse Rc s)
    (Rc ^ 2 * (-2 * r / Rc ^ 2)) r :=
    (hasDerivAt_interiorSphereLapse Rc r).const_mul (Rc ^ 2)
  have hg0 : Rc ^ 2 * interiorSphereLapse Rc r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hRc) hne
  have hq := (hasDerivAt_id r).div hg hg0
  have hq' : deriv (fun s : ℝ => s / (Rc ^ 2 * interiorSphereLapse Rc s)) r
      = (1 * (Rc ^ 2 * interiorSphereLapse Rc r) - r * (Rc ^ 2 * (-2 * r / Rc ^ 2)))
        / (Rc ^ 2 * interiorSphereLapse Rc r) ^ 2 := hq.deriv
  rw [hq']
  simp only [interiorSphereLapse]
  field_simp
  ring

/-- The radial derivative of `Γφᵣφ`, off the centre. -/
lemma deriv_interiorSphereChristoffel_ph_rph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 3 1 3) r = -(r ^ 2)⁻¹ := by
  have he : (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 3 1 3) =ᶠ[nhds r] fun s
    => s⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    rw [interiorSphereChristoffel_ph_rph Rc Ra t s θ φ hs hsin]
    simp [one_div]
  rw [he.deriv_eq]
  exact (hasDerivAt_inv hr).deriv

/-- The `r`-derivative of `Γʳθθ`, which the angular Ricci components need. -/
lemma deriv_interiorSphereChristoffel_r_thth (Rc Ra t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 1 2 2) r
      = -(1 - 3 * r ^ 2 / Rc ^ 2) := by
  have h : (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 1 2 2)
      = fun s => -s * interiorSphereLapse Rc s := by
    funext s
    rw [interiorSphereChristoffel_r_thth Rc Ra t s θ φ]
  rw [h]
  have hd : HasDerivAt (fun s : ℝ => -s * interiorSphereLapse Rc s)
      (-(interiorSphereLapse Rc r) + r * (2 * r / Rc ^ 2)) r := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) r := (hasDerivAt_id r).neg
    have h2 := h1.mul (hasDerivAt_interiorSphereLapse Rc r)
    convert h2 using 1
    ring
  rw [hd.deriv]
  simp [interiorSphereLapse]
  ring

/-- The `r`-derivative of `Γθᵣθ`, off the centre. -/
lemma deriv_interiorSphereChristoffel_th_rth (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 2 1 2) r = -(r ^ 2)⁻¹ := by
  have he : (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 2 1 2) =ᶠ[nhds r] fun s
    => s⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    rw [interiorSphereChristoffel_th_rth Rc Ra t s θ φ hs]
    simp [one_div]
  rw [he.deriv_eq]
  exact (hasDerivAt_inv hr).deriv

/-- The `θ`-derivative of `Γθφφ`, which the angular Ricci components need. -/
lemma deriv_interiorSphereChristoffel_th_phph_th (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ 2 3 3) θ
      = Real.sin θ ^ 2 - Real.cos θ ^ 2 := by
  have h : (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ 2 3 3)
      = fun s => -(Real.sin s * Real.cos s) := by
    funext s
    rw [interiorSphereChristoffel_th_phph Rc Ra t r s φ hr]
    ring
  rw [h]
  have hd : HasDerivAt (fun s : ℝ => -(Real.sin s * Real.cos s))
      (Real.sin θ ^ 2 - Real.cos θ ^ 2) θ := by
    have h1 := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have h2 := h1.neg
    convert h2 using 1
    ring
  exact hd.deriv

/-- The derivative of the cotangent, written as `cos θ / sin θ`. -/
lemma deriv_cos_div_sin (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => Real.cos s / Real.sin s) θ = -((Real.sin θ) ^ 2)⁻¹ := by
  have hd := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin
  have hd' : deriv (fun s : ℝ => Real.cos s / Real.sin s) θ
      = (-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2 :=
    hd.deriv
  rw [hd']
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The `θ`-derivative of `Γφθφ = cot θ`, off the axis. -/
lemma deriv_interiorSphereChristoffel_ph_thph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ 3 2 3) θ
      = -((Real.sin θ) ^ 2)⁻¹ := by
  have hopen : IsOpen {y : ℝ | Real.sin y ≠ 0} :=
    isOpen_ne.preimage Real.continuous_sin
  have he : (fun s : ℝ => interiorSphereChristoffel Rc Ra t r s φ 3 2 3)
      =ᶠ[nhds θ] fun s => Real.cos s / Real.sin s := by
    filter_upwards [hopen.mem_nhds hsin] with s hs
    rw [interiorSphereChristoffel_ph_thph Rc Ra t r s φ hr hs]
  rw [he.deriv_eq]
  exact deriv_cos_div_sin θ hsin

/-- The derivative of `r a`, in the shape the angular sums produce. -/
lemma deriv_mul_interiorSphereLapse (Rc r : ℝ) :
    deriv (fun s : ℝ => s * interiorSphereLapse Rc s) r = 1 - 3 * r ^ 2 / Rc ^ 2 := by
  have hp : HasDerivAt (fun s : ℝ => s ^ 3 / Rc ^ 2) (3 * r ^ 2 / Rc ^ 2) r := by
    simpa using (hasDerivAt_pow 3 r).div_const (Rc ^ 2)
  have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) r := hasDerivAt_id r
  have h := hid.sub hp
  have hd : HasDerivAt (fun s : ℝ => s - s ^ 3 / Rc ^ 2) (1 - 3 * r ^ 2 / Rc ^ 2) r := by
    convert h using 1
  have hfun : (fun s : ℝ => s * interiorSphereLapse Rc s) = fun s => s - s ^ 3 / Rc ^ 2 := by
    funext s
    simp [interiorSphereLapse]
    ring
  rw [hfun, hd.deriv]

/-- The negative of the square of the lapse coefficient, which is the time-time
entry of the metric, has the corresponding negative derivative. -/
lemma deriv_neg_sq_interiorSphereLapseCoefficient (Rc Ra r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    deriv (fun s : ℝ => -((interiorSphereLapseCoefficient Rc Ra s) ^ 2)) r
      = -(2 * interiorSphereLapseCoefficient Rc Ra r *
          ((0 : ℝ) - 1 / 2 * (-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r))))) := by
  have hd := ((hasDerivAt_interiorSphereLapseCoefficient Rc Ra r hRc h).pow 2).neg
  convert hd.deriv
  simp

/-- The first sum at `(θ, θ)`: only the `r`-derivative of `Γʳθθ` survives. -/
lemma interiorSphereRicci_thth_sum1 (Rc Ra t r θ φ : ℝ) :
    Finset.univ.sum (fun m : Fin 4 => interiorSphereChristoffelDeriv Rc Ra t r θ φ m m 2 2)
      = -(1 - 3 * r ^ 2 / Rc ^ 2) := by
  simp [Fin.sum_univ_four, interiorSphereChristoffelDeriv, interiorSphereChristoffel_t_thth, interiorSphereChristoffel_th_thth,
    interiorSphereChristoffel_ph_thth, deriv_interiorSphereChristoffel_r_thth]

/-- The second sum at `(θ, θ)`: only the `θ`-derivative of `Γφθφ` survives. -/
lemma interiorSphereRicci_thth_sum2 (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    Finset.univ.sum (fun m : Fin 4 => interiorSphereChristoffelDeriv Rc Ra t r θ φ 2 m 2 m)
      = -((Real.sin θ) ^ 2)⁻¹ := by
  simp [Fin.sum_univ_four, interiorSphereChristoffelDeriv, interiorSphereChristoffel_t_tht, interiorSphereChristoffel_r_thr,
    interiorSphereChristoffel_th_thth, deriv_interiorSphereChristoffel_ph_thph, hr, hsin]

/-- The third sum at `(θ, θ)`: the trace of the connection against `Γⁿθθ`. -/
lemma interiorSphereRicci_thth_sum3 (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
        interiorSphereChristoffel Rc Ra t r θ φ m m n * interiorSphereChristoffel Rc Ra t r θ φ n 2 2))
      = -(r * interiorSphereLapse Rc r) *
          (r / (2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r) * interiorSphereLapseCoefficient Rc Ra r))
        - r ^ 2 / Rc ^ 2 - 2 * interiorSphereLapse Rc r := by
  have hne : interiorSphereLapse Rc r ≠ 0 := ne_of_gt h
  simp [Fin.sum_univ_four, interiorSphereChristoffel_t_tr, interiorSphereChristoffel_r_rr, interiorSphereChristoffel_th_thr,
    interiorSphereChristoffel_ph_phr, interiorSphereChristoffel_r_thth,
      interiorSphereChristoffel_t_tt, interiorSphereChristoffel_t_tht,
    interiorSphereChristoffel_r_thr, interiorSphereChristoffel_t_thth,
      interiorSphereChristoffel_th_thth, interiorSphereChristoffel_ph_thth,
    interiorSphereChristoffel_th_thph, interiorSphereChristoffel_0_02,
      interiorSphereChristoffel_0_03, interiorSphereChristoffel_1_10,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_1_13,
      interiorSphereChristoffel_2_20, interiorSphereChristoffel_3_30,
    interiorSphereChristoffel_0_21, interiorSphereChristoffel_0_23,
      interiorSphereChristoffel_1_20, interiorSphereChristoffel_1_23,
    interiorSphereChristoffel_3_20, interiorSphereChristoffel_3_21, hRc, hr, h, hA, hsin]
  field_simp
  ring

/-- The fourth sum at `(θ, θ)`. -/
lemma interiorSphereRicci_thth_sum4 (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hsin : Real.sin θ ≠ 0) :
    Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
        interiorSphereChristoffel Rc Ra t r θ φ n 2 m * interiorSphereChristoffel Rc Ra t r θ φ m 2 n))
      = -2 * interiorSphereLapse Rc r + (Real.cos θ / Real.sin θ) ^ 2 := by
  have hne : interiorSphereLapse Rc r ≠ 0 := ne_of_gt h
  simp [Fin.sum_univ_four, interiorSphereChristoffel_th_rth, interiorSphereChristoffel_ph_thph, interiorSphereChristoffel_r_thth,
    interiorSphereChristoffel_th_thr, interiorSphereChristoffel_t_tt,
      interiorSphereChristoffel_t_tht, interiorSphereChristoffel_r_thr,
    interiorSphereChristoffel_t_thth, interiorSphereChristoffel_th_thth,
      interiorSphereChristoffel_ph_thth, interiorSphereChristoffel_th_thph,
    interiorSphereChristoffel_0_02, interiorSphereChristoffel_0_03,
      interiorSphereChristoffel_1_10, interiorSphereChristoffel_1_12,
    interiorSphereChristoffel_1_13, interiorSphereChristoffel_2_20,
      interiorSphereChristoffel_3_30, interiorSphereChristoffel_0_21,
    interiorSphereChristoffel_0_23, interiorSphereChristoffel_1_20,
      interiorSphereChristoffel_1_23, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, hr, h, hsin]
  field_simp
  ring

/-- The radial derivative of `Γʳₜₜ` in the undifferentiated form, which is
`Γʳₜₜ`'s own derivative read off the differentiated form. -/
lemma deriv_interiorSphereChristoffel_r_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    deriv (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 1 0 0) r
      = (Real.sqrt (interiorSphereLapse Rc r) * interiorSphereLapseCoefficient Rc Ra r
          - r ^ 2 * interiorSphereLapseCoefficient Rc Ra r
              / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r))
          + r ^ 2 / (2 * Rc ^ 2)) / (2 * Rc ^ 2) := by
  have hcont : Continuous (fun s : ℝ => interiorSphereLapse Rc s) := by
    unfold interiorSphereLapse
    fun_prop
  have hopen : IsOpen {s : ℝ | 0 < interiorSphereLapse Rc s} :=
    isOpen_lt continuous_const hcont
  have hfun : (fun s : ℝ => interiorSphereChristoffel Rc Ra t s θ φ 1 0 0)
      =ᶠ[nhds r] fun s =>
        s * Real.sqrt (interiorSphereLapse Rc s) * interiorSphereLapseCoefficient Rc Ra s
          / (2 * Rc ^ 2) := by
    filter_upwards [hopen.mem_nhds h] with s hs
    exact interiorSphereChristoffel_r_tt' Rc Ra t s θ φ hRc hs
  rw [hfun.deriv_eq]
  exact deriv_interiorSphereChristoffel_r_tt' Rc Ra r hRc h

/-! ## E. The diagonal components -/

/-- `R_{θθ}`, the angular component of the Ricci tensor of the interior. -/
lemma interiorSphereRicci_thth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 2 2
      = 2 * r ^ 2 / Rc ^ 2 - r * interiorSphereLapse Rc r *
          (r / (2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r) * interiorSphereLapseCoefficient Rc Ra r))
            := by
  have htrig : (Real.cos θ / Real.sin θ) ^ 2 = ((Real.sin θ) ^ 2)⁻¹ - 1 := by
    have h1 : ((Real.sin θ) ^ 2)⁻¹ - (Real.cos θ / Real.sin θ) ^ 2 = 1 := by
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq θ]
    linarith
  simp only [interiorSphereRicci]
  rw [interiorSphereRicci_thth_sum1, interiorSphereRicci_thth_sum2 Rc Ra t r θ φ hr hsin,
    interiorSphereRicci_thth_sum3 Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereRicci_thth_sum4 Rc Ra t r θ φ hr h hsin]
  rw [htrig]
  ring

/-- `R_tt = 3 √a A/(2Rc²)`, the time-time component of the Ricci tensor. -/
lemma interiorSphereRicci_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 0 0
      = 3 * Real.sqrt (interiorSphereLapse Rc r) * interiorSphereLapseCoefficient Rc Ra r /
        (2 * Rc ^ 2) := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have hne : interiorSphereLapse Rc r ≠ 0 := ne_of_gt h
  have hs : Real.sqrt (interiorSphereLapse Rc r) ^ 2 = interiorSphereLapse Rc r :=
    Real.sq_sqrt (le_of_lt h)
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv, interiorSphereChristoffel_t_tr, interiorSphereChristoffel_r_tt',
    interiorSphereChristoffel_r_rr, interiorSphereChristoffel_th_thr,
      interiorSphereChristoffel_ph_phr, interiorSphereChristoffel_t_tt,
    interiorSphereChristoffel_t_tht, interiorSphereChristoffel_r_thr,
      interiorSphereChristoffel_t_thth, interiorSphereChristoffel_th_thth,
    interiorSphereChristoffel_ph_thth, interiorSphereChristoffel_th_thph,
      interiorSphereChristoffel_2_00, interiorSphereChristoffel_3_00,
    interiorSphereChristoffel_1_01, interiorSphereChristoffel_1_02,
      interiorSphereChristoffel_1_03, interiorSphereChristoffel_2_01,
    interiorSphereChristoffel_2_02, interiorSphereChristoffel_2_03,
      interiorSphereChristoffel_3_01, interiorSphereChristoffel_3_02,
    interiorSphereChristoffel_3_03, interiorSphereChristoffel_0_02,
      interiorSphereChristoffel_0_03,
    deriv_interiorSphereChristoffel_r_tt, deriv_interiorSphereChristoffel_r_tt', hRc, hr, h, hA, hsin]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- `R_rr = 2/(Rc² a) - 1/(2Rc² A √a)`, the radial component of the Ricci
tensor; this is `(4A - √a)/(2Rc² a A)` and equals `4π(ρ - p)/a`. -/
lemma interiorSphereRicci_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 1 1
      = 2 / (Rc ^ 2 * interiorSphereLapse Rc r)
        - 1 /
          (2 * Rc ^ 2 * interiorSphereLapseCoefficient Rc Ra r * Real.sqrt (interiorSphereLapse Rc r))
          := by
  have hsub := interiorSphereLapseCoefficientSecond_sub Rc r hRc h
  have hA'' : interiorSphereLapseCoefficientSecond Rc r
      = r * interiorSphereLapseCoefficientDeriv Rc r / (Rc ^ 2 * interiorSphereLapse Rc r)
        + 1 / (2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)) := by
    linarith
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv, interiorSphereChristoffel_t_tr',
    interiorSphereChristoffel_t_rt', interiorSphereChristoffel_r_rr,
      interiorSphereChristoffel_th_rth, interiorSphereChristoffel_ph_rph,
    interiorSphereChristoffel_th_thr, interiorSphereChristoffel_ph_phr,
      interiorSphereChristoffel_t_tt, interiorSphereChristoffel_t_tht,
    interiorSphereChristoffel_r_thr, interiorSphereChristoffel_t_thth,
      interiorSphereChristoffel_th_thth, interiorSphereChristoffel_ph_thth,
    interiorSphereChristoffel_th_thph, interiorSphereChristoffel_0_11,
      interiorSphereChristoffel_2_11, interiorSphereChristoffel_3_11,
    interiorSphereChristoffel_2_10, interiorSphereChristoffel_0_12,
      interiorSphereChristoffel_3_10, interiorSphereChristoffel_0_13,
    interiorSphereChristoffel_3_12, interiorSphereChristoffel_2_13,
      interiorSphereChristoffel_1_10, interiorSphereChristoffel_1_12,
    interiorSphereChristoffel_1_13, interiorSphereChristoffel_2_00,
      interiorSphereChristoffel_3_00, interiorSphereChristoffel_0_02,
    interiorSphereChristoffel_0_03, interiorSphereChristoffel_2_20,
      interiorSphereChristoffel_3_30, interiorSphereChristoffel_0_21,
    interiorSphereChristoffel_0_23, interiorSphereChristoffel_1_20,
      interiorSphereChristoffel_1_23, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, deriv_interiorSphereChristoffel_t_rt,
      deriv_interiorSphereChristoffel_r_rr,
    deriv_interiorSphereChristoffel_th_rth, deriv_interiorSphereChristoffel_ph_rph, hRc, hr, h, hA, hsin]
  rw [hA'']
  field_simp
  ring

/-- `R_φφ = sin²θ (2r²/Rc² - r a A'/A)`, which is `sin²θ R_θθ`. -/
lemma interiorSphereRicci_phph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicci Rc Ra t r θ φ 3 3
      = Real.sin θ ^ 2 * (2 * r ^ 2 / Rc ^ 2
          - r * interiorSphereLapse Rc r * (interiorSphereLapseCoefficientDeriv Rc r / interiorSphereLapseCoefficient Rc Ra r)) := by
  simp [interiorSphereRicci, Fin.sum_univ_four, interiorSphereChristoffelDeriv, interiorSphereChristoffel_r_phph,
    interiorSphereChristoffel_th_phph, interiorSphereChristoffel_ph_phph,
      interiorSphereChristoffel_t_tr', interiorSphereChristoffel_r_rr,
    interiorSphereChristoffel_th_thr, interiorSphereChristoffel_ph_phr,
      interiorSphereChristoffel_ph_phth, interiorSphereChristoffel_t_tt,
    interiorSphereChristoffel_t_tht, interiorSphereChristoffel_r_thr,
      interiorSphereChristoffel_t_thth, interiorSphereChristoffel_th_thth,
    interiorSphereChristoffel_ph_thth, interiorSphereChristoffel_th_thph,
      interiorSphereChristoffel_0_33, interiorSphereChristoffel_0_30,
    interiorSphereChristoffel_0_31, interiorSphereChristoffel_0_32,
      interiorSphereChristoffel_1_30, interiorSphereChristoffel_1_31,
    interiorSphereChristoffel_1_32, interiorSphereChristoffel_2_30,
      interiorSphereChristoffel_2_31, interiorSphereChristoffel_2_32,
    interiorSphereChristoffel_3_30, interiorSphereChristoffel_0_02,
      interiorSphereChristoffel_0_03, interiorSphereChristoffel_1_10,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_1_13,
      interiorSphereChristoffel_2_20, interiorSphereChristoffel_2_00,
    interiorSphereChristoffel_3_00, interiorSphereChristoffel_1_20,
      interiorSphereChristoffel_1_23, interiorSphereChristoffel_2_10,
    interiorSphereChristoffel_2_13, interiorSphereChristoffel_0_21,
      interiorSphereChristoffel_0_23, interiorSphereChristoffel_3_20,
    interiorSphereChristoffel_3_21, interiorSphereChristoffel_0_11,
      interiorSphereChristoffel_2_11, interiorSphereChristoffel_3_11,
    deriv_mul_interiorSphereLapse, deriv_interiorSphereChristoffel_th_phph_th, hRc, hr, h, hA, hsin]
  field_simp
  ring_nf


end GeneralRelativity.InitialData
