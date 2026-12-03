/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.InteriorSphereMetric
public import Gravitation.InteriorSphereSpatial

/-!

# The connection of the constant-density interior

## i. Overview

The metric of `Gravitation.InteriorSphereMetric` depends on the coordinates only
through `r` and `θ`, so the derivative a Christoffel symbol needs in a coordinate
direction is one in `r`, one in `θ`, or zero.  This file records that derivative,
builds the connection out of the inverse metric and it, and evaluates the nine
nonvanishing symbols in the areal coordinates `(t, r, θ, φ)`.

The symbols are the input of the curvature computation of the interior; the
metric and its inverse are the separate objects recorded in
`Gravitation.InteriorSphereMetric`.

## ii. Key results

* `interiorSphereMetricDeriv` : the derivative of a metric component in a
  coordinate direction.
* `interiorSphereChristoffel` : the Christoffel symbol `Γⁱⱼₖ` of the interior.
* `interiorSphereChristoffel_t_tr`, `_r_tt`, `_r_rr`, `_r_thth`, `_th_rth`,
  `_r_phph`, `_th_phph`, `_ph_rph`, `_ph_thph` : the nine nonvanishing symbols.
* `interiorSphereChristoffel_symm` : the interchange of the lower indices.
* `interiorSphereChristoffel_0_00` and the rest : the remaining symbols vanish.

## iii. Table of contents

- A. Derivatives of the metric components
- B. The Christoffel symbols
  - B.1. The symbol as a function of the metric
  - B.2. The nine nonvanishing values
- C. The symbols that vanish
  - C.1. The symmetry of the lower indices
  - C.2. The vanishing symbols

## iv. References

* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of
  Fluid*, Phys. Rev. 55 (1939), 364-373. [ref: Tolman1939, pp. 364-373]

-/

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix

/-! ## A. Derivatives of the metric components -/

/-- The derivative of a metric component in the direction of the coordinate
numbered `n`, at the point `(t, r, θ, φ)`. -/
noncomputable def interiorSphereMetricDeriv (Rc Ra t r θ φ : ℝ) (n i j : Fin 4) : ℝ :=
  if n = 1 then deriv (fun s : ℝ => interiorSphereMetric Rc Ra t s θ φ i j) r
  else if n = 2 then deriv (fun s : ℝ => interiorSphereMetric Rc Ra t r s φ i j) θ
  else 0

/-! ## B. The Christoffel symbols -/

/-! ### B.1. The symbol as a function of the metric -/

/-- The Christoffel symbol `Γⁱⱼₖ` of the interior metric at a point, built from
the inverse metric and the coordinate derivatives of the metric. -/
noncomputable def interiorSphereChristoffel (Rc Ra t r θ φ : ℝ) (i j k : Fin 4) : ℝ :=
  1 / 2 * ∑ m : Fin 4, interiorSphereMetricInv Rc Ra t r θ φ i m *
    (interiorSphereMetricDeriv Rc Ra t r θ φ j m k
      + interiorSphereMetricDeriv Rc Ra t r θ φ k m j
      - interiorSphereMetricDeriv Rc Ra t r θ φ m j k)

/-! ### B.2. The nine nonvanishing values -/

/-- The square root of the radial factor is differentiable, with derivative
`-r/(Rc² √a)`. -/
lemma hasDerivAt_sqrt_interiorSphereLapse (Rc r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    HasDerivAt (fun s : ℝ => Real.sqrt (interiorSphereLapse Rc s))
      (-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r))) r := by
  have hd := (hasDerivAt_interiorSphereLapse Rc r).sqrt (ne_of_gt h)
  convert hd using 1
  have hRc2 : Rc ^ 2 ≠ 0 := pow_ne_zero 2 hRc
  field_simp [hRc2]

/-- The lapse coefficient of the interior is differentiable; the derivative is
written in the form the subtraction of the two terms produces. -/
lemma hasDerivAt_interiorSphereLapseCoefficient (Rc Ra r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    HasDerivAt (interiorSphereLapseCoefficient Rc Ra)
      ((0 : ℝ) - 1 / 2 * (-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)))) r := by
  have hs := (hasDerivAt_sqrt_interiorSphereLapse Rc r hRc h).const_mul (1 / 2)
  have hc := (hasDerivAt_const (x := r)
    (c := 3 / 2 * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2))).sub hs
  have hfun : interiorSphereLapseCoefficient Rc Ra
      = (fun _ : ℝ => 3 / 2 * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2))
        - fun y => 1 / 2 * Real.sqrt (interiorSphereLapse Rc y) := by
    funext x
    simp [interiorSphereLapseCoefficient, interiorSphereLapse]
  rw [hfun]
  exact hc

/-- The square of the lapse coefficient differentiates to `2 A A'`. -/
lemma deriv_sq_interiorSphereLapseCoefficient (Rc Ra r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    deriv (fun s : ℝ => (interiorSphereLapseCoefficient Rc Ra s) ^ 2) r
      = 2 * interiorSphereLapseCoefficient Rc Ra r *
          ((0 : ℝ) - 1 / 2 * (-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)))) := by
  have hd := (hasDerivAt_interiorSphereLapseCoefficient Rc Ra r hRc h).pow 2
  convert hd.deriv
  simp

/-- The radial-radial component differentiates to `2r/(Rc² a²)`. -/
lemma deriv_interiorSphereMetric_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : interiorSphereLapse Rc r ≠ 0) :
    deriv (fun s : ℝ => interiorSphereMetric Rc Ra t s θ φ 1 1)
      r = 2 * r / (Rc ^ 2 * interiorSphereLapse Rc r ^ 2) := by
  simpa [interiorSphereMetric, interiorSphereLapse] using
    (hasDerivAt_inv_interiorSphereLapse Rc r hRc h).deriv

/-- The `θθ` component differentiates to `2r`. -/
lemma deriv_interiorSphereMetric_thth (Rc Ra t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorSphereMetric Rc Ra t s θ φ 2 2) r = 2 * r := by
  have hfun : (fun s : ℝ => interiorSphereMetric Rc Ra t s θ φ 2 2) = fun s => s ^ 2 := by
    funext s
    simp [interiorSphereMetric]
  rw [hfun]
  simp

/-- The `φφ` component differentiates to `2r sin²θ`. -/
lemma deriv_interiorSphereMetric_phph (Rc Ra t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorSphereMetric Rc Ra t s θ φ 3 3) r = 2 * r * Real.sin θ ^ 2 := by
  have hfun : (fun s : ℝ => interiorSphereMetric Rc Ra t s θ φ 3 3)
      = fun s => s ^ 2 * Real.sin θ ^ 2 := by
    funext s
    simp [interiorSphereMetric]
  rw [hfun]
  simp

/-- `Γᵗₜᵣ = A'/A`, with `A` the lapse coefficient. -/
lemma interiorSphereChristoffel_t_tr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 0 1
      = r / (2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)
          * interiorSphereLapseCoefficient Rc Ra r) := by
  simp only [interiorSphereChristoffel, Fin.sum_univ_four]
  simp only [interiorSphereMetricDeriv]
  simp [interiorSphereMetric, interiorSphereMetricInv]
  rw [deriv_sq_interiorSphereLapseCoefficient Rc Ra r hRc h]
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  field_simp [hA, hs0]
  ring

/-- `Γʳₜₜ = a A A'`, with `a = 1 - r²/Rc²` and `A` the lapse coefficient. -/
lemma interiorSphereChristoffel_r_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 0 0
      = interiorSphereLapse Rc r * interiorSphereLapseCoefficient Rc Ra r *
          (r / (2 * Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r))) := by
  simp only [interiorSphereChristoffel, Fin.sum_univ_four]
  simp only [interiorSphereMetricDeriv]
  simp [interiorSphereMetric, interiorSphereMetricInv]
  rw [deriv_sq_interiorSphereLapseCoefficient Rc Ra r hRc h]
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  field_simp [hs0]
  simp only [interiorSphereLapse]
  field_simp
  ring

/-- `Γʳᵣᵣ = r/(Rc² a)`, with `a = 1 - r²/Rc²`. -/
lemma interiorSphereChristoffel_r_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 1 1 = r / (Rc ^ 2 * interiorSphereLapse Rc r) := by
  have hne : interiorSphereLapse Rc r ≠ 0 := ne_of_gt h
  simp only [interiorSphereChristoffel, Fin.sum_univ_four, interiorSphereMetricDeriv]
  rw [deriv_interiorSphereMetric_rr Rc Ra t r θ φ hRc hne]
  simp [interiorSphereMetric, interiorSphereMetricInv, interiorSphereLapse]
  field_simp [hRc, hne]

/-- `Γʳθθ = -r a`. -/
lemma interiorSphereChristoffel_r_thth (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 2 2 = -r * interiorSphereLapse Rc r := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, interiorSphereMetric,
    interiorSphereMetricInv, interiorSphereLapse]
  ring

/-- `Γθᵣθ = 1/r`. -/
lemma interiorSphereChristoffel_th_rth (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 1 2 = 1 / r := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]
  field_simp

/-- `Γʳφφ = -r a sin²θ`. -/
lemma interiorSphereChristoffel_r_phph (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 3 3
      = -r * interiorSphereLapse Rc r * Real.sin θ ^ 2 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv, interiorSphereLapse]
  ring

/-- `Γθφφ = -sinθ cosθ`. -/
lemma interiorSphereChristoffel_th_phph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 3 3 = -Real.sin θ * Real.cos θ := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]
  field_simp [hr]

/-- `Γφᵣφ = 1/r`. -/
lemma interiorSphereChristoffel_ph_rph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 1 3 = 1 / r := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]
  field_simp [hr, hsin]

/-- `Γφθφ = cot θ`. -/
lemma interiorSphereChristoffel_ph_thph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 2 3 = Real.cos θ / Real.sin θ := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]
  field_simp [hr, hsin]

/-! ## C. The symbols that vanish -/

/-! ### C.1. The symmetry of the lower indices -/

/-- The metric is symmetric, which is what makes the lower indices of the
Christoffel symbols interchangeable. -/
lemma interiorSphereMetric_symm (Rc Ra t r θ φ : ℝ) (i j : Fin 4) :
    interiorSphereMetric Rc Ra t r θ φ i j = interiorSphereMetric Rc Ra t r θ φ j i := by
  fin_cases i <;> fin_cases j <;> simp [interiorSphereMetric]

/-- The derivative of a metric component may be taken in either order of its
two indices. -/
lemma interiorSphereMetricDeriv_symm (Rc Ra t r θ φ : ℝ) (n i j : Fin 4) :
    interiorSphereMetricDeriv Rc Ra t r θ φ n i j
      = interiorSphereMetricDeriv Rc Ra t r θ φ n j i := by
  have hr : (fun s : ℝ => interiorSphereMetric Rc Ra t s θ φ i j)
      = fun s => interiorSphereMetric Rc Ra t s θ φ j i := by
    funext s
    exact interiorSphereMetric_symm Rc Ra t s θ φ i j
  have hth : (fun s : ℝ => interiorSphereMetric Rc Ra t r s φ i j)
      = fun s => interiorSphereMetric Rc Ra t r s φ j i := by
    funext s
    exact interiorSphereMetric_symm Rc Ra t r s φ i j
  simp only [interiorSphereMetricDeriv]
  split_ifs <;> simp only [hr, hth]

/-- The two lower indices of a Christoffel symbol may be exchanged, since the
metric is symmetric. -/
lemma interiorSphereChristoffel_symm (Rc Ra t r θ φ : ℝ) (i j k : Fin 4) :
    interiorSphereChristoffel Rc Ra t r θ φ i j k
      = interiorSphereChristoffel Rc Ra t r θ φ i k j := by
  simp only [interiorSphereChristoffel]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [interiorSphereMetricDeriv_symm Rc Ra t r θ φ m k j]
  ring

/-- `Γ^θ_{θr} = 1/r`, the mirror image of `Γ^θ_{rθ}`, off the centre. -/
lemma interiorSphereChristoffel_th_thr (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 2 1 = 1 / r := by
  rw [interiorSphereChristoffel_symm Rc Ra t r θ φ 2 2 1]
  exact interiorSphereChristoffel_th_rth Rc Ra t r θ φ hr

/-- `Γ^φ_{φr} = 1/r`, the mirror image of `Γ^φ_{rφ}`, off the centre and the
axis. -/
lemma interiorSphereChristoffel_ph_phr (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 3 1 = 1 / r := by
  rw [interiorSphereChristoffel_symm Rc Ra t r θ φ 3 3 1]
  exact interiorSphereChristoffel_ph_rph Rc Ra t r θ φ hr hsin

/-- `Γ^φ_{φθ} = cot θ`, the mirror image of `Γ^φ_{θφ}`, off the axis. -/
lemma interiorSphereChristoffel_ph_phth (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 3 2 = Real.cos θ / Real.sin θ := by
  rw [interiorSphereChristoffel_symm Rc Ra t r θ φ 3 3 2]
  exact interiorSphereChristoffel_ph_thph Rc Ra t r θ φ hr hsin


/-- The symbol with indices `2 2 3` vanishes: of the two angular symbols with
two `θ`s and one `φ` only `Γφθφ` is a cotangent. -/
lemma interiorSphereChristoffel_th_thph (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 2 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 0 0` vanishes. -/
lemma interiorSphereChristoffel_t_tt (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 0 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 2 0` vanishes. -/
lemma interiorSphereChristoffel_t_tht (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 2 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 2 1` vanishes. -/
lemma interiorSphereChristoffel_r_thr (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 2 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 2 2` vanishes. -/
lemma interiorSphereChristoffel_t_thth (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 2 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 2 2` vanishes. -/
lemma interiorSphereChristoffel_th_thth (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 2 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 2 2` vanishes. -/
lemma interiorSphereChristoffel_ph_thth (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 2 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 0 2` vanishes. -/
lemma interiorSphereChristoffel_0_02 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 0 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 0 3` vanishes. -/
lemma interiorSphereChristoffel_0_03 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 0 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 1 0` vanishes. -/
lemma interiorSphereChristoffel_1_10 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 1 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 1 2` vanishes. -/
lemma interiorSphereChristoffel_1_12 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 1 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 1 3` vanishes. -/
lemma interiorSphereChristoffel_1_13 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 1 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 2 0` vanishes. -/
lemma interiorSphereChristoffel_2_20 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 2 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 3 0` vanishes. -/
lemma interiorSphereChristoffel_3_30 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 3 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 2 1` vanishes. -/
lemma interiorSphereChristoffel_0_21 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 2 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 2 3` vanishes. -/
lemma interiorSphereChristoffel_0_23 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 2 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 2 0` vanishes. -/
lemma interiorSphereChristoffel_1_20 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 2 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 2 3` vanishes. -/
lemma interiorSphereChristoffel_1_23 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 2 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 2 0` vanishes. -/
lemma interiorSphereChristoffel_3_20 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 2 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 2 1` vanishes. -/
lemma interiorSphereChristoffel_3_21 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 2 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 3 3` vanishes. -/
lemma interiorSphereChristoffel_ph_phph (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 3 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]
/-- The symbol with indices `2 0 0` vanishes. -/
lemma interiorSphereChristoffel_2_00 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 0 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 0 0` vanishes. -/
lemma interiorSphereChristoffel_3_00 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 0 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 0 1` vanishes. -/
lemma interiorSphereChristoffel_1_01 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 0 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 0 2` vanishes. -/
lemma interiorSphereChristoffel_1_02 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 0 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 0 3` vanishes. -/
lemma interiorSphereChristoffel_1_03 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 0 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 0 1` vanishes. -/
lemma interiorSphereChristoffel_2_01 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 0 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 0 2` vanishes. -/
lemma interiorSphereChristoffel_2_02 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 0 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 0 3` vanishes. -/
lemma interiorSphereChristoffel_2_03 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 0 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 0 1` vanishes. -/
lemma interiorSphereChristoffel_3_01 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 0 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 0 2` vanishes. -/
lemma interiorSphereChristoffel_3_02 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 0 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 0 3` vanishes. -/
lemma interiorSphereChristoffel_3_03 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 0 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]
/-- The symbol with indices `0 1 1` vanishes. -/
lemma interiorSphereChristoffel_0_11 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 1 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 1 1` vanishes. -/
lemma interiorSphereChristoffel_2_11 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 1 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 1 1` vanishes. -/
lemma interiorSphereChristoffel_3_11 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 1 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 1 0` vanishes. -/
lemma interiorSphereChristoffel_2_10 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 1 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 1 2` vanishes. -/
lemma interiorSphereChristoffel_0_12 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 1 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 1 0` vanishes. -/
lemma interiorSphereChristoffel_3_10 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 1 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 1 3` vanishes. -/
lemma interiorSphereChristoffel_0_13 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 1 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `3 1 2` vanishes. -/
lemma interiorSphereChristoffel_3_12 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 3 1 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 1 3` vanishes. -/
lemma interiorSphereChristoffel_2_13 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 1 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]
/-- The symbol with indices `0 3 3` vanishes. -/
lemma interiorSphereChristoffel_0_33 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 3 3 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 3 0` vanishes. -/
lemma interiorSphereChristoffel_0_30 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 3 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 3 1` vanishes. -/
lemma interiorSphereChristoffel_0_31 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 3 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `0 3 2` vanishes. -/
lemma interiorSphereChristoffel_0_32 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 0 3 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 3 0` vanishes. -/
lemma interiorSphereChristoffel_1_30 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 3 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 3 1` vanishes. -/
lemma interiorSphereChristoffel_1_31 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 3 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `1 3 2` vanishes. -/
lemma interiorSphereChristoffel_1_32 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 1 3 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 3 0` vanishes. -/
lemma interiorSphereChristoffel_2_30 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 3 0 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 3 1` vanishes. -/
lemma interiorSphereChristoffel_2_31 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 3 1 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]

/-- The symbol with indices `2 3 2` vanishes. -/
lemma interiorSphereChristoffel_2_32 (Rc Ra t r θ φ : ℝ) :
    interiorSphereChristoffel Rc Ra t r θ φ 2 3 2 = 0 := by
  simp [interiorSphereChristoffel, interiorSphereMetricDeriv, Fin.sum_univ_four,
    interiorSphereMetric, interiorSphereMetricInv]
end GeneralRelativity.InitialData
