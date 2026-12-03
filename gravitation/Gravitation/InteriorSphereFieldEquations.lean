/-
# The interior of a constant-density sphere, as a single file

This file is a final artefact, not a library module: it is meant to be read and
checked on its own rather than used further. It therefore repeats whatever
definitions it needs instead of importing them from the library.

## What is proved here

The interior of a constant-density sphere of density `ρ` and radius `Ra` carries
the metric in areal coordinates `(t, r, θ, φ)`

`ds² = -(1 - r²/Rc²) dt² + dr²/(1 - r²/Rc²) + r² (dθ² + sin²θ dφ²)`,

with `Rc² = Ra³/(2M)`, equal to `3/(8πρ)`. This file establishes the metric and
its inverse and proves they are mutually inverse, which is the first thing any
later curvature computation needs.

## A. The metric

### A.1. Components
-/

import Mathlib

-- Some matrix entries need the closing `ring` and others are already closed,
-- so the combinator is conditional; the style linters read it as redundant.
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

open Matrix

/-- The interior metric of a constant-density sphere, evaluated at
`(t, r, θ, φ)`. The radius `Rc` is the Schwarzschild radius of the mass the
sphere would have if its density were continued to `r = Rc`. -/
def interiorMetric (Rc _t r θ _φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(1 - r ^ 2 / Rc ^ 2), 0, 0, 0;
     0, (1 - r ^ 2 / Rc ^ 2)⁻¹, 0, 0;
     0, 0, r ^ 2, 0;
     0, 0, 0, r ^ 2 * Real.sin θ ^ 2]

/-- The inverse of `interiorMetric`. -/
def interiorMetricInv (Rc _t r θ _φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ -((1 - r ^ 2 / Rc ^ 2)⁻¹), 0, 0, 0;
     0, 1 - r ^ 2 / Rc ^ 2, 0, 0;
     0, 0, (r ^ 2)⁻¹, 0;
     0, 0, 0, (r ^ 2 * Real.sin θ ^ 2)⁻¹]

/-! ### A.2. The two matrices are inverse to each other -/

/-- Away from the centre, off the axis, and away from `r = Rc`, the inverse
matrix really inverts the metric. -/
lemma interiorMetric_mul_inv (Rc t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hf : 1 - r ^ 2 / Rc ^ 2 ≠ 0) :
    interiorMetric Rc t r θ φ * interiorMetricInv Rc t r θ φ = 1 := by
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
    simp [interiorMetric, interiorMetricInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hRc, hf, hr2, h3, hk] <;> try ring

/-- The same, with the two factors the other way round. -/
lemma interiorMetric_inv_mul (Rc t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hf : 1 - r ^ 2 / Rc ^ 2 ≠ 0) :
    interiorMetricInv Rc t r θ φ * interiorMetric Rc t r θ φ = 1 := by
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
    simp [interiorMetric, interiorMetricInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hRc, hf, hr2, h3, hk] <;> try ring

/-! ## B. The lapse factor

Every derivative below is taken in `r` alone, at fixed `t`, `θ`, `φ`. -/

/-- The factor `1 - r²/Rc²` that appears in both the time and the radial
component of the interior metric. -/
def lapseSq (Rc r : ℝ) : ℝ := 1 - r ^ 2 / Rc ^ 2

/-- Its derivative in `r`. -/
lemma hasDerivAt_lapseSq (Rc r : ℝ) :
    HasDerivAt (lapseSq Rc) (-2 * r / Rc ^ 2) r := by
  have h : HasDerivAt (fun r : ℝ => r ^ 2 / Rc ^ 2) (2 * r / Rc ^ 2) r := by
    simpa using (hasDerivAt_pow 2 r).div_const (Rc ^ 2)
  have h' := (hasDerivAt_const (x := r) (c := (1 : ℝ))).sub h
  convert h' using 1
  · funext x
    simp [lapseSq, Pi.sub_apply]
  · ring

/-- The derivative of its reciprocal, wherever the factor does not vanish. -/
lemma hasDerivAt_inv_lapseSq (Rc r : ℝ) (hRc : Rc ≠ 0) (h : lapseSq Rc r ≠ 0) :
    HasDerivAt (fun r : ℝ => (lapseSq Rc r)⁻¹)
      (2 * r / (Rc ^ 2 * (lapseSq Rc r) ^ 2)) r := by
  have h' := (hasDerivAt_lapseSq Rc r).inv h
  convert h' using 1
  have hRc2 : Rc ^ 2 ≠ 0 := pow_ne_zero 2 hRc
  field_simp [lapseSq, hRc, hRc2, h]
  try ring

/-! ### B.2. Derivatives of the metric components in `r`

These are the only derivatives the Christoffel symbols of this metric use. -/

/-- The time-time component differentiates to `2r/Rc²`. -/
lemma deriv_metric_tt (Rc t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorMetric Rc t s θ φ 0 0) r = 2 * r / Rc ^ 2 := by
  simp [interiorMetric]

/-- The radial-radial component differentiates to `2r/(Rc² a²)`. -/
lemma deriv_metric_rr (Rc t r θ φ : ℝ) (hRc : Rc ≠ 0) (h : lapseSq Rc r ≠ 0) :
    deriv (fun s : ℝ => interiorMetric Rc t s θ φ 1 1)
      r = 2 * r / (Rc ^ 2 * lapseSq Rc r ^ 2) := by
  simpa [interiorMetric, lapseSq] using (hasDerivAt_inv_lapseSq Rc r hRc h).deriv

/-- The `θθ` component differentiates to `2r`. -/
lemma deriv_metric_thth (Rc t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorMetric Rc t s θ φ 2 2) r = 2 * r := by
  simp [interiorMetric]

/-- The `φφ` component differentiates to `2r sin²θ`. -/
lemma deriv_metric_phph (Rc t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorMetric Rc t s θ φ 3 3) r = 2 * r * Real.sin θ ^ 2 := by
  simp [interiorMetric]

end
