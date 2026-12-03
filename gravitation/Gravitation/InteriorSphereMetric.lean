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
needs; the spatial metric of the slice is the separate object recorded in
`Gravitation.InteriorSphereSpatial`.

## Warning: the time-time coefficient is not yet the interior one

The entry recorded here, `-(1 - r^2 / Rc^2)`, is the vacuum (de Sitter)
coefficient.  For a constant-density interior it is instead

`-((3/2) cos χ_a - (1/2) √(1 - r^2 / Rc^2))^2`,

with `sin χ_a = Ra / Rc`, which is the coefficient `gttIn` of
`PhyslibAlpha.Relativity.General.Schwarzschild.IncompressibleSphere`, taken up
to the sign of the signature.  The radial and angular entries here agree with
that file.  Correcting the time-time entry, and with it the Christoffel symbols
that depend on it, is outstanding.

## ii. Key results

* `interiorSphereMetric`, `interiorSphereMetricInv` : the metric and its inverse.
* `interiorSphereMetric_mul_inv` : the inverse relation in product order.
* `interiorSphereMetric_inv_mul` : the inverse relation in the other order.

## iii. Table of contents

- A. The metric and its inverse
- B. The inverse relation

## iv. References

* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of
  Fluid*, Phys. Rev. 55 (1939), 364-373. [ref: Tolman1939, pp. 364-373]

-/

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix

/-! ## A. The metric and its inverse -/

/-- The metric of the constant-density interior at the point `(t, r, θ, φ)`. -/
noncomputable def interiorSphereMetric (Rc : ℝ) (_t r θ _φ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(1 - r ^ 2 / Rc ^ 2), 0, 0, 0;
     0, (1 - r ^ 2 / Rc ^ 2)⁻¹, 0, 0;
     0, 0, r ^ 2, 0;
     0, 0, 0, r ^ 2 * Real.sin θ ^ 2]

/-- The inverse of `interiorSphereMetric`: reciprocal entries on the diagonal and
zero elsewhere. -/
noncomputable def interiorSphereMetricInv (Rc : ℝ) (_t r θ _φ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![ -((1 - r ^ 2 / Rc ^ 2)⁻¹), 0, 0, 0;
     0, 1 - r ^ 2 / Rc ^ 2, 0, 0;
     0, 0, (r ^ 2)⁻¹, 0;
     0, 0, 0, (r ^ 2 * Real.sin θ ^ 2)⁻¹]

/-! ## B. The inverse relation

On the regular domain the two matrices multiply to the identity, in either
order. -/

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Away from the centre, off the axis and away from `r = Rc`, the inverse
metric multiplies the metric to the identity. -/
lemma interiorSphereMetric_mul_inv (Rc t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hf : 1 - r ^ 2 / Rc ^ 2 ≠ 0) :
    interiorSphereMetric Rc t r θ φ * interiorSphereMetricInv Rc t r θ φ = 1 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h3 : r ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  have hk : Rc ^ 2 - r ^ 2 ≠ 0 := by
    have hsplit : Rc ^ 2 * (1 - r ^ 2 / Rc ^ 2) = Rc ^ 2 - r ^ 2 := by
      field_simp
    rw [← hsplit]
    exact mul_ne_zero (pow_ne_zero 2 hRc) hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interiorSphereMetric, interiorSphereMetricInv, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    field_simp [hRc, hf, hr2, h3, hk] <;> try ring

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- The same relation with the two factors the other way round. -/
lemma interiorSphereMetric_inv_mul (Rc t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hf : 1 - r ^ 2 / Rc ^ 2 ≠ 0) :
    interiorSphereMetricInv Rc t r θ φ * interiorSphereMetric Rc t r θ φ = 1 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h3 : r ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  have hk : Rc ^ 2 - r ^ 2 ≠ 0 := by
    have hsplit : Rc ^ 2 * (1 - r ^ 2 / Rc ^ 2) = Rc ^ 2 - r ^ 2 := by
      field_simp
    rw [← hsplit]
    exact mul_ne_zero (pow_ne_zero 2 hRc) hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interiorSphereMetric, interiorSphereMetricInv, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    field_simp [hRc, hf, hr2, h3, hk] <;> try ring

end GeneralRelativity.InitialData
