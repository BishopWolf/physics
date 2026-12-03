/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.SobolevInitialData

/-!

# The spatial metric of the constant-density interior slice

## i. Overview

The interior of a constant-density sphere is a part of a three-sphere of
curvature radius `Rc`.  Written in the areal radius `r` the spatial metric is
`diag((1 - r^2 / Rc^2)^-1, r^2, r^2 sin^2 θ)`, and its inverse replaces each
entry by the reciprocal.  This file records that metric and its inverse, and
proves the componentwise inverse relation on the regular coordinate domain
`Rc ≠ 0`, `r ≠ 0`, `sin θ ≠ 0`, `1 - r^2 / Rc^2 ≠ 0`.

The metric is the input to the computation of the slice's scalar curvature
`³R = 6 / Rc^2`, which is what the density component of the Einstein tensor
reduces to; that curvature computation is not done here.

## ii. Key results

* `interiorSphereSpatial`, `interiorSphereSpatialInv` : the metric and inverse.
* `interiorSphereSpatialInv_mul` : the inverse relation `g^-1 g = 1`.
* `interiorSphereSpatialInv_unique` : the inverse relation in product order.
* `interiorSphereLapse`, `hasDerivAt_interiorSphereLapse` : the lapse factor
  `1 - r^2 / Rc^2` and its radial derivative.
* `hasDerivAt_inv_interiorSphereLapse` : the radial derivative of its reciprocal.

## iii. Table of contents

- A. The metric and its inverse
- B. The inverse relation
- C. The lapse factor and its derivatives

## iv. References

* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of
  Fluid*, Phys. Rev. 55 (1939), 364-373. [ref: Tolman1939, pp. 364-373]

-/

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix

/-- Spatial metric of the constant-density interior, in the areal radius `r`:
`diag((1 - r^2 / Rc^2)^-1, r^2, r^2 sin^2 θ)`. -/
noncomputable def interiorSphereSpatial (Rc : ℝ) (y : SpaceChart) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = j then
      (if i = 0 then (1 - (y 0) ^ 2 / Rc ^ 2)⁻¹
       else if i = 1 then (y 0) ^ 2
       else (y 0) ^ 2 * Real.sin (y 1) ^ 2)
    else 0

/-- The inverse of `interiorSphereSpatial`: reciprocal entries on the diagonal and
zero elsewhere. -/
noncomputable def interiorSphereSpatialInv (Rc : ℝ) (y : SpaceChart) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = j then
      (if i = 0 then 1 - (y 0) ^ 2 / Rc ^ 2
       else if i = 1 then ((y 0) ^ 2)⁻¹
       else ((y 0) ^ 2 * Real.sin (y 1) ^ 2)⁻¹)
    else 0

/-- On the regular domain the inverse metric multiplies the metric to the
identity. -/
lemma interiorSphereSpatialInv_mul (Rc : ℝ) (x : SpaceChart)
    (hr : x 0 ≠ 0) (hsin : Real.sin (x 1) ≠ 0)
    (hf : 1 - (x 0) ^ 2 / Rc ^ 2 ≠ 0) :
    interiorSphereSpatialInv Rc x * interiorSphereSpatial Rc x = 1 := by
  have hr2 : (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hs : (x 0) ^ 2 * Real.sin (x 1) ^ 2 ≠ 0 := mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interiorSphereSpatial, interiorSphereSpatialInv, Matrix.mul_apply]
  all_goals field_simp [hf, hr2, hsin]

/-- On the regular domain the metric multiplies its inverse to the identity. -/
lemma interiorSphereSpatial_mul_inv (Rc : ℝ) (x : SpaceChart)
    (hr : x 0 ≠ 0) (hsin : Real.sin (x 1) ≠ 0)
    (hf : 1 - (x 0) ^ 2 / Rc ^ 2 ≠ 0) :
    interiorSphereSpatial Rc x * interiorSphereSpatialInv Rc x = 1 := by
  have hr2 : (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hs : (x 0) ^ 2 * Real.sin (x 1) ^ 2 ≠ 0 := mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interiorSphereSpatial, interiorSphereSpatialInv, Matrix.mul_apply]
  all_goals field_simp [hf, hr2, hsin]

/-! ### C. The lapse factor and its derivatives

The Christoffel symbols of the interior need only the radial derivative of the
lapse factor `1 - r^2 / Rc^2` and of its reciprocal. -/

/-- The lapse factor of the interior at areal radius `r`. -/
noncomputable def interiorSphereLapse (Rc : ℝ) (r : ℝ) : ℝ := 1 - r ^ 2 / Rc ^ 2

/-- The radial derivative of the lapse factor. -/
lemma hasDerivAt_interiorSphereLapse (Rc r : ℝ) :
    HasDerivAt (interiorSphereLapse Rc) (-2 * r / Rc ^ 2) r := by
  have h : HasDerivAt (fun s : ℝ => s ^ 2 / Rc ^ 2) (2 * r / Rc ^ 2) r := by
    simpa using (hasDerivAt_pow 2 r).div_const (Rc ^ 2)
  have h' := (hasDerivAt_const (x := r) (c := (1 : ℝ))).sub h
  convert h' using 1
  · funext x
    simp [interiorSphereLapse, Pi.sub_apply]
  · ring

/-- The radial derivative of the reciprocal of the lapse factor, wherever that
factor does not vanish. -/
lemma hasDerivAt_inv_interiorSphereLapse (Rc r : ℝ) (hRc : Rc ≠ 0)
    (h : interiorSphereLapse Rc r ≠ 0) :
    HasDerivAt (fun s : ℝ => (interiorSphereLapse Rc s)⁻¹)
      (2 * r / (Rc ^ 2 * interiorSphereLapse Rc r ^ 2)) r := by
  have h' := (hasDerivAt_interiorSphereLapse Rc r).inv h
  convert h' using 1
  have hRc2 : Rc ^ 2 ≠ 0 := pow_ne_zero 2 hRc
  field_simp [interiorSphereLapse, hRc, hRc2, h]

end GeneralRelativity.InitialData
