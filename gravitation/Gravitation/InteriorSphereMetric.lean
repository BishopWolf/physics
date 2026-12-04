/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.SobolevInitialData

/-!

# The four-dimensional metric of the constant-density interior

## i. Overview

The interior of a constant-density sphere carries, in areal coordinates
`(t, r, θ, φ)`, the metric

`ds² = -(1 - r^2 / Rc^2) dt^2 + dr^2 / (1 - r^2 / Rc^2) + r^2 (dθ^2 + sin^2 θ dφ^2)`,

where `Rc` is the Schwarzschild radius of the mass the sphere would have if its
density were continued to `r = Rc`.  This file records that metric and its
inverse, and proves the componentwise inverse relation away from the centre, the
axis and the horizon.

The four-dimensional metric is what the curvature computation of the interior
needs; the connection built from it and the inverse is the separate object
recorded in `Gravitation.InteriorSphereConnection`, and the spatial metric of
the slice the one in `Gravitation.InteriorSphereSpatial`.


## ii. Key results

* `interiorSphereLapseCoefficient` : the time-time coefficient of the interior.
* `interiorSphereMetric`, `interiorSphereMetricInv` : the metric and its inverse.
* `interiorSphereMetric_mul_inv` : the inverse relation in product order.
* `interiorSphereMetric_inv_mul` : the inverse relation in the other order.

## iii. Table of contents

- A. The metric and its inverse
- B. The inverse relation
- D. The components of the inverse metric
- E. The components of the metric

## iv. References

* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of
  Fluid*, Phys. Rev. 55 (1939), 364-373. [ref: Tolman1939, pp. 364-373]

-/

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix

/-! ## A. The metric and its inverse -/

/-- The coefficient multiplying `dt` in the constant-density interior,
`3/2 cos χ_a - 1/2 √(1 - r^2 / Rc^2)` with `sin χ_a = Ra / Rc`
(Schwarzschild's interior solution). -/
noncomputable def interiorSphereLapseCoefficient (Rc Ra r : ℝ) : ℝ :=
  3 / 2 * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2) - 1 / 2 * Real.sqrt (1 - r ^ 2 / Rc ^ 2)

/-- The metric of the constant-density interior at the point `(t, r, θ, φ)`. -/
noncomputable def interiorSphereMetric (Rc Ra : ℝ) (_t r θ _φ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-((interiorSphereLapseCoefficient Rc Ra r) ^ 2), 0, 0, 0;
     0, (1 - r ^ 2 / Rc ^ 2)⁻¹, 0, 0;
     0, 0, r ^ 2, 0;
     0, 0, 0, r ^ 2 * Real.sin θ ^ 2]

/-- The inverse of `interiorSphereMetric`: reciprocal entries on the diagonal and
zero elsewhere. -/
noncomputable def interiorSphereMetricInv (Rc Ra : ℝ) (_t r θ _φ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![ -(((interiorSphereLapseCoefficient Rc Ra r) ^ 2)⁻¹), 0, 0, 0;
     0, 1 - r ^ 2 / Rc ^ 2, 0, 0;
     0, 0, (r ^ 2)⁻¹, 0;
     0, 0, 0, (r ^ 2 * Real.sin θ ^ 2)⁻¹]

/-! ## B. The inverse relation

On the regular domain the two matrices multiply to the identity, in either
order. -/

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Away from the centre, off the axis, away from `r = Rc` and where the lapse
coefficient does not vanish, the inverse metric multiplies the metric to the
identity. -/
lemma interiorSphereMetric_mul_inv (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hf : 1 - r ^ 2 / Rc ^ 2 ≠ 0)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    interiorSphereMetric Rc Ra t r θ φ * interiorSphereMetricInv Rc Ra t r θ φ = 1 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h3 : r ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  have hA2 : (interiorSphereLapseCoefficient Rc Ra r) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hk : Rc ^ 2 - r ^ 2 ≠ 0 := by
    have hsplit : Rc ^ 2 * (1 - r ^ 2 / Rc ^ 2) = Rc ^ 2 - r ^ 2 := by
      field_simp
    rw [← hsplit]
    exact mul_ne_zero (pow_ne_zero 2 hRc) hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interiorSphereMetric, interiorSphereMetricInv, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    field_simp [hRc, hf, hr2, h3, hA2, hk]

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- The same relation with the two factors the other way round. -/
lemma interiorSphereMetric_inv_mul (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hf : 1 - r ^ 2 / Rc ^ 2 ≠ 0)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    interiorSphereMetricInv Rc Ra t r θ φ * interiorSphereMetric Rc Ra t r θ φ = 1 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h3 : r ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  have hA2 : (interiorSphereLapseCoefficient Rc Ra r) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hk : Rc ^ 2 - r ^ 2 ≠ 0 := by
    have hsplit : Rc ^ 2 * (1 - r ^ 2 / Rc ^ 2) = Rc ^ 2 - r ^ 2 := by
      field_simp
    rw [← hsplit]
    exact mul_ne_zero (pow_ne_zero 2 hRc) hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interiorSphereMetric, interiorSphereMetricInv, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    field_simp [hRc, hf, hr2, h3, hA2, hk]

/-! ## D. The components of the inverse metric

The entries of `interiorSphereMetricInv`, entry by entry, and the off-diagonal
ones vanish. These are what the raised-index stress-energy tensor needs. -/

/-- `g^{tt} = -1/A²`. -/
lemma interiorSphereMetricInv_tt (Rc Ra t r θ φ : ℝ) :
    interiorSphereMetricInv Rc Ra t r θ φ 0 0
      = -((interiorSphereLapseCoefficient Rc Ra r) ^ 2)⁻¹ := by
  simp [interiorSphereMetricInv]

/-- `g^{rr} = 1 - r²/Rc²`. -/
lemma interiorSphereMetricInv_rr (Rc Ra t r θ φ : ℝ) :
    interiorSphereMetricInv Rc Ra t r θ φ 1 1 = 1 - r ^ 2 / Rc ^ 2 := by
  simp [interiorSphereMetricInv]

/-- `g^{θθ} = r⁻²`. -/
lemma interiorSphereMetricInv_thth (Rc Ra t r θ φ : ℝ) :
    interiorSphereMetricInv Rc Ra t r θ φ 2 2 = (r ^ 2)⁻¹ := by
  simp [interiorSphereMetricInv]

/-- `g^{φφ} = (r² sin²θ)⁻¹`. -/
lemma interiorSphereMetricInv_phph (Rc Ra t r θ φ : ℝ) :
    interiorSphereMetricInv Rc Ra t r θ φ 3 3 = (r ^ 2 * Real.sin θ ^ 2)⁻¹ := by
  simp [interiorSphereMetricInv]

/-- The inverse metric is diagonal. -/
lemma interiorSphereMetricInv_eq_zero (Rc Ra t r θ φ : ℝ) {i j : Fin 4} (h : i ≠ j) :
    interiorSphereMetricInv Rc Ra t r θ φ i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [interiorSphereMetricInv]


/-! ## E. The components of the metric

The entries of `interiorSphereMetric`, entry by entry, and the off-diagonal ones
vanish. These are what the Einstein tensor and its raised form need. -/

/-- `g_tt = -A²`. -/
lemma interiorSphereMetric_tt (Rc Ra t r θ φ : ℝ) :
    interiorSphereMetric Rc Ra t r θ φ 0 0
      = -((interiorSphereLapseCoefficient Rc Ra r) ^ 2) := by
  simp [interiorSphereMetric]

/-- `g_rr = (1 - r²/Rc²)⁻¹`. -/
lemma interiorSphereMetric_rr (Rc Ra t r θ φ : ℝ) :
    interiorSphereMetric Rc Ra t r θ φ 1 1 = (1 - r ^ 2 / Rc ^ 2)⁻¹ := by
  simp [interiorSphereMetric]

/-- `g_θθ = r²`. -/
lemma interiorSphereMetric_thth (Rc Ra t r θ φ : ℝ) :
    interiorSphereMetric Rc Ra t r θ φ 2 2 = r ^ 2 := by
  simp [interiorSphereMetric]

/-- `g_φφ = r² sin²θ`. -/
lemma interiorSphereMetric_phph (Rc Ra t r θ φ : ℝ) :
    interiorSphereMetric Rc Ra t r θ φ 3 3 = r ^ 2 * Real.sin θ ^ 2 := by
  simp [interiorSphereMetric]

/-- The metric is diagonal. -/
lemma interiorSphereMetric_eq_zero (Rc Ra t r θ φ : ℝ) {i j : Fin 4} (h : i ≠ j) :
    interiorSphereMetric Rc Ra t r θ φ i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [interiorSphereMetric]

end GeneralRelativity.InitialData
