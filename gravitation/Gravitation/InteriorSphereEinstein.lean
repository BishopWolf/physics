/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.InteriorSphereCurvature

/-!

# The Einstein tensor of the constant-density interior

## i. Overview

The Einstein tensor is contracted from the Ricci tensor of
`Gravitation.InteriorSphereCurvature` and its trace.  This file records the
trace and the four diagonal components of `G = Ric - ½ R g`: the time-time one
is `3A²/Rc²`, which through the Einstein equations is the constant density
`3/(8πRc²)`, and the radial and angular ones are the pressure, which vanishes at
the surface because the lapse coefficient and `√a` agree there.

## ii. Key results

* `interiorSphereRicciScalar` : the trace `R = g^{μν}R_{μν}`.
* `interiorSphereRicciScalar_eq` : its value `6/Rc² - 3√a/(A Rc²)`.
* `interiorSphereEinstein` : the Einstein tensor `G_{μν}`.
* `interiorSphereEinstein_tt`, `_rr`, `_thth`, `_phph` : the diagonal values.

## iii. Table of contents

- A. The Ricci scalar
- B. The Einstein tensor

## iv. References

* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of
  Fluid*, Phys. Rev. 55 (1939), 364-373. [ref: Tolman1939, pp. 364-373]

-/

-- The proofs are ported from the self-contained file in `Solutions/`, where the
-- same steps need a few more simp lemmas than each one consumes, and where
-- some components close in `field_simp` and others in the chain after it, so
-- the combinators are conditional.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix

/-! ## A. The Ricci scalar -/

/-- The Ricci scalar, contracted with the inverse metric of A.1. -/
noncomputable def interiorSphereRicciScalar (Rc Ra t r θ φ : ℝ) : ℝ :=
  -interiorSphereRicci Rc Ra t r θ φ 0 0 / interiorSphereLapseCoefficient Rc Ra r ^ 2
    + interiorSphereLapse Rc r * interiorSphereRicci Rc Ra t r θ φ 1 1
    + interiorSphereRicci Rc Ra t r θ φ 2 2 / r ^ 2
    + interiorSphereRicci Rc Ra t r θ φ 3 3 / (r ^ 2 * Real.sin θ ^ 2)

/-! ## B. The Einstein tensor -/

/-- The Einstein tensor `G_{μν} = R_{μν} - ½ R g_{μν}`. -/
noncomputable def interiorSphereEinstein (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  interiorSphereRicci Rc Ra t r θ φ i j
    - 1 / 2 * interiorSphereMetric Rc Ra t r θ φ i j * interiorSphereRicciScalar Rc Ra t r θ φ

/-- The Einstein tensor is diagonal: off the diagonal both the Ricci tensor and
the metric vanish, so the field equations have no mixed component. -/
lemma interiorSphereEinstein_eq_zero (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    interiorSphereEinstein Rc Ra t r θ φ i j = 0 := by
  simp only [interiorSphereEinstein,
    interiorSphereRicci_eq_zero Rc Ra t r θ φ hRc hr h hA hsin hij,
    interiorSphereMetric_eq_zero Rc Ra t r θ φ hij, mul_zero, zero_mul, sub_zero]

/-- `R = 6/R_c² - 3√a/(A R_c²)`: the three diagonal components contribute
`2/R_c²` each, and the radial and angular ones bring `√a/A`. -/
lemma interiorSphereRicciScalar_eq (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereRicciScalar Rc Ra t r θ φ
      = 6 / Rc ^ 2 - 3 * Real.sqrt (interiorSphereLapse Rc r) /
        (interiorSphereLapseCoefficient Rc Ra r * Rc ^ 2) := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (interiorSphereLapse Rc r) * Real.sqrt (interiorSphereLapse Rc r) =
    interiorSphereLapse Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  simp only [interiorSphereRicciScalar, interiorSphereRicci_tt Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereRicci_rr Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereRicci_thth Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereRicci_phph Rc Ra t r θ φ hRc hr h hA hsin, interiorSphereLapseCoefficientDeriv]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- The `(t,t)` component of the Einstein tensor is `3A²/R_c²`, so
`8πρ = -G^t_t = 3/R_c²` is the constant density `3/(8πR_c²)`: the density
field equation of the incompressible interior. -/
lemma interiorSphereEinstein_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 0 0 = 3 * interiorSphereLapseCoefficient Rc Ra r ^
      2 / Rc ^ 2 := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (interiorSphereLapse Rc r) * Real.sqrt (interiorSphereLapse Rc r) =
    interiorSphereLapse Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  have hg : interiorSphereMetric Rc Ra t r θ φ 0 0 =
    -(interiorSphereLapseCoefficient Rc Ra r ^ 2) := by
    simp [interiorSphereMetric]
  simp only [interiorSphereEinstein, hg, interiorSphereRicciScalar_eq Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereRicci_tt Rc Ra t r θ φ hRc hr h hA hsin]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- The `(r,r)` component of the Einstein tensor is `(√a/A - 1)/(R_c² a)`, so
`8πp = G^r_r = (√a/A - 1)/R_c²`. Since `A = √a` at `r = Ra`, the pressure
vanishes there, and it is positive inside. -/
lemma interiorSphereEinstein_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 1 1
      = (Real.sqrt (interiorSphereLapse Rc r) / interiorSphereLapseCoefficient Rc Ra r - 1)
        / (Rc ^ 2 * interiorSphereLapse Rc r) := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (interiorSphereLapse Rc r) * Real.sqrt (interiorSphereLapse Rc r) =
    interiorSphereLapse Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  have hg : interiorSphereMetric Rc Ra t r θ φ 1 1 = (interiorSphereLapse Rc r)⁻¹ := by
    simp [interiorSphereMetric, interiorSphereLapse]
  simp only [interiorSphereEinstein, hg, interiorSphereRicciScalar_eq Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereRicci_rr Rc Ra t r θ φ hRc hr h hA hsin]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- The `(θ,θ)` component of the Einstein tensor is `r²(√a/A - 1)/R_c²`, which is
`8πp r²` for the same pressure the radial component gives: the angular and
radial field equations agree, which is hydrostatic balance. -/
lemma interiorSphereEinstein_thth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 2 2
      = (Real.sqrt (interiorSphereLapse Rc r) / interiorSphereLapseCoefficient Rc Ra r - 1)
        * r ^ 2 / Rc ^ 2 := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (interiorSphereLapse Rc r) * Real.sqrt (interiorSphereLapse Rc r) =
    interiorSphereLapse Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  have hg : interiorSphereMetric Rc Ra t r θ φ 2 2 = r ^ 2 := by
    simp [interiorSphereMetric]
  simp only [interiorSphereEinstein, hg, interiorSphereRicciScalar_eq Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereRicci_thth Rc Ra t r θ φ hRc hr h hA hsin]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- The `(φ,φ)` component is `sin²θ` times the `(θ,θ)` one, as the symmetry of
the metric forces. -/
lemma interiorSphereEinstein_phph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 3 3
      = Real.sin θ ^ 2 * ((Real.sqrt (interiorSphereLapse Rc r) / interiorSphereLapseCoefficient Rc Ra r - 1)
          * r ^ 2 / Rc ^ 2) := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (interiorSphereLapse Rc r) * Real.sqrt (interiorSphereLapse Rc r) =
    interiorSphereLapse Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  have hg : interiorSphereMetric Rc Ra t r θ φ 3 3 = r ^ 2 * Real.sin θ ^ 2 := by
    simp [interiorSphereMetric]
  simp only [interiorSphereEinstein, hg, interiorSphereRicciScalar_eq Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereRicci_phph Rc Ra t r θ φ hRc hr h hA hsin, interiorSphereLapseCoefficientDeriv]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

end GeneralRelativity.InitialData
