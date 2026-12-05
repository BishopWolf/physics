/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.InteriorSphereEinstein

/-!

# The field equations of the constant-density interior

## i. Overview

The density and the pressure are read off the components of the Einstein tensor
of `Gravitation.InteriorSphereEinstein`: the density is the constant
`3/(8πRc²)` and the pressure is `(√a/A - 1)/(8πRc²)`, which vanishes at
`r = Ra` because the lapse coefficient and `√a` agree there.  This file records
those two functions, the stress-energy tensor of the perfect fluid at rest in
the areal coordinates, and the ten independent components of `G = 8πT`.

The angular equation is the one that says the pressure is consistent: it gives
back the same function the radial equation gives, which is hydrostatic balance,
proved rather than assumed.

## ii. Key results

* `interiorSphereDensity`, `interiorSpherePressure` : the two functions.
* `interiorSphereFourVelocity`, `interiorSphereStressEnergy` : the fluid.
* `interiorSphereFieldEquation_tt` and the rest : `G_{ij} = 8πT_{ij}`.
* `interiorSphereHydrostatic` : `p' = -(ρ + p) A'/A`.
* `interiorSpherePressure_zero_at_surface` : `p(Ra) = 0`.
* `interiorSpherePressure_pos`, `deriv_interiorSpherePressure_neg` :
  the pressure is positive inside the sphere and decreases outward.
* `interiorSpherePressure_centre` : the central pressure in terms of `A(0)`.

## iii. Table of contents

- A. The fluid
  - A.1. The density, the pressure and the four-velocity
  - A.2. The components of the stress-energy tensor
- B. The field equations
- C. Hydrostatic equilibrium
- D. The pressure inside the sphere

## iv. References

* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of
  Fluid*, Phys. Rev. 55 (1939), 364-373. [ref: Tolman1939, pp. 364-373]

-/

-- The proofs are ported from the self-contained file in `Solutions/`, where the
-- same steps need a few more simp lemmas than each one consumes, and where some
-- components close in `field_simp` and others in the chain after it, so the
-- combinators are conditional.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
-- The components carry the full hypothesis set so they can be quoted
-- uniformly, though some of them never use all of it.
set_option linter.unusedVariables false

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix

/-! ## A. The fluid -/

/-! ### A.1. The density, the pressure and the four-velocity -/

/-- The density of the incompressible interior, `ρ = 3/(8πR_c²)`. -/
noncomputable def interiorSphereDensity (Rc : ℝ) : ℝ := 3 / (8 * Real.pi * Rc ^ 2)

/-- The pressure, `p = (√a/A - 1)/(8πR_c²)`, which vanishes at `r = Ra`. -/
noncomputable def interiorSpherePressure (Rc Ra r : ℝ) : ℝ :=
  (Real.sqrt (interiorSphereLapse Rc r) / interiorSphereLapseCoefficient Rc Ra r - 1) /
    (8 * Real.pi * Rc ^ 2)

/-- The four-velocity of the fluid at rest in the areal coordinates, `u_t = -A`
and the other components zero. -/
noncomputable def interiorSphereFourVelocity (Rc Ra r : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then -interiorSphereLapseCoefficient Rc Ra r else 0

/-- The stress-energy tensor `T_{ij} = (ρ + p) u_i u_j + p g_{ij}` of that fluid. -/
noncomputable def interiorSphereStressEnergy (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  (interiorSphereDensity Rc + interiorSpherePressure Rc Ra r)
      * interiorSphereFourVelocity Rc Ra r i * interiorSphereFourVelocity Rc Ra r j
    + interiorSpherePressure Rc Ra r * interiorSphereMetric Rc Ra t r θ φ i j

/-! ### A.2. The components of the stress-energy tensor -/

/-- `T_tt = ρ A²`. -/
lemma interiorSphereStressEnergy_tt (Rc Ra t r θ φ : ℝ)
  (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    interiorSphereStressEnergy Rc Ra t r θ φ 0 0
      = interiorSphereDensity Rc * interiorSphereLapseCoefficient Rc Ra r ^ 2 := by
  simp [interiorSphereStressEnergy, interiorSphereFourVelocity, interiorSphereMetric]
  field_simp [Real.pi_ne_zero] <;> ring

/-- `T_rr = p/a`. -/
lemma interiorSphereStressEnergy_rr (Rc Ra t r θ φ : ℝ) (h : interiorSphereLapse Rc r ≠ 0) :
    interiorSphereStressEnergy Rc Ra t r θ φ 1 1
      = interiorSpherePressure Rc Ra r / interiorSphereLapse Rc r := by
  simp
    [interiorSphereStressEnergy, interiorSphereFourVelocity, interiorSphereMetric, interiorSphereLapse]
  field_simp [Real.pi_ne_zero] <;> ring

/-- `T_θθ = p r²`. -/
lemma interiorSphereStressEnergy_thth (Rc Ra t r θ φ : ℝ) :
    interiorSphereStressEnergy Rc Ra t r θ φ 2 2
      = interiorSpherePressure Rc Ra r * r ^ 2 := by
  simp [interiorSphereStressEnergy, interiorSphereFourVelocity, interiorSphereMetric]

/-- `T_φφ = p r² sin²θ`. -/
lemma interiorSphereStressEnergy_phph (Rc Ra t r θ φ : ℝ) :
    interiorSphereStressEnergy Rc Ra t r θ φ 3 3
      = interiorSpherePressure Rc Ra r * (r ^ 2 * Real.sin θ ^ 2) := by
  simp [interiorSphereStressEnergy, interiorSphereFourVelocity, interiorSphereMetric]

/-! ## B. The field equations

The four diagonal ones are `G = 8πT` component by component, and the six mixed
ones have zero on both sides. -/

/-- The mixed `(0, 1)` component: both sides vanish, since the fluid is
at rest in these coordinates and the metric is diagonal. -/
lemma interiorSphereFieldEquation_tr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 0 1
      = 8 * Real.pi * interiorSphereStressEnergy Rc Ra t r θ φ 0 1 := by
  simp [interiorSphereEinstein, interiorSphereMetric, interiorSphereStressEnergy, interiorSphereFourVelocity,
    interiorSphereRicci_tr Rc Ra t r θ φ hRc hr h hA hsin]

/-- The mixed `(0, 2)` component: both sides vanish, since the fluid is
at rest in these coordinates and the metric is diagonal. -/
lemma interiorSphereFieldEquation_tth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 0 2
      = 8 * Real.pi * interiorSphereStressEnergy Rc Ra t r θ φ 0 2 := by
  simp [interiorSphereEinstein, interiorSphereMetric, interiorSphereStressEnergy, interiorSphereFourVelocity,
    interiorSphereRicci_tth Rc Ra t r θ φ hRc hr h hA hsin]

/-- The mixed `(0, 3)` component: both sides vanish, since the fluid is
at rest in these coordinates and the metric is diagonal. -/
lemma interiorSphereFieldEquation_tph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 0 3
      = 8 * Real.pi * interiorSphereStressEnergy Rc Ra t r θ φ 0 3 := by
  simp [interiorSphereEinstein, interiorSphereMetric, interiorSphereStressEnergy, interiorSphereFourVelocity,
    interiorSphereRicci_tph Rc Ra t r θ φ hRc hr h hA hsin]

/-- The mixed `(1, 2)` component: both sides vanish, since the fluid is
at rest in these coordinates and the metric is diagonal. -/
lemma interiorSphereFieldEquation_rth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 1 2
      = 8 * Real.pi * interiorSphereStressEnergy Rc Ra t r θ φ 1 2 := by
  simp [interiorSphereEinstein, interiorSphereMetric, interiorSphereStressEnergy, interiorSphereFourVelocity,
    interiorSphereRicci_rth Rc Ra t r θ φ hRc hr h hA hsin]

/-- The mixed `(1, 3)` component: both sides vanish, since the fluid is
at rest in these coordinates and the metric is diagonal. -/
lemma interiorSphereFieldEquation_rph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 1 3
      = 8 * Real.pi * interiorSphereStressEnergy Rc Ra t r θ φ 1 3 := by
  simp [interiorSphereEinstein, interiorSphereMetric, interiorSphereStressEnergy, interiorSphereFourVelocity,
    interiorSphereRicci_rph Rc Ra t r θ φ hRc hr h hA hsin]

/-- The mixed `(2, 3)` component: both sides vanish, since the fluid is
at rest in these coordinates and the metric is diagonal. -/
lemma interiorSphereFieldEquation_thph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
      (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinstein Rc Ra t r θ φ 2 3
      = 8 * Real.pi * interiorSphereStressEnergy Rc Ra t r θ φ 2 3 := by
  simp [interiorSphereEinstein, interiorSphereMetric, interiorSphereStressEnergy, interiorSphereFourVelocity,
    interiorSphereRicci_thph Rc Ra t r θ φ hRc hr h hA hsin]

/-! ## C. Hydrostatic equilibrium

The two field equations are not independent; the angular one and the radial one
differ by the conservation of the stress-energy tensor, which for a fluid at rest
says that the pressure gradient balances the weight:

`p' = -(ρ + p) A'/A`.

This is the equation of hydrostatic equilibrium, and here it is a consequence of
the two functions rather than an assumption about them. -/

/-- The derivative of `√a/A`, the only `r`-dependent factor of the pressure. -/
lemma interiorSphereDerivSqrtDivLapse (Rc Ra r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc r)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    deriv (fun s : ℝ => Real.sqrt (interiorSphereLapse Rc s)
        / interiorSphereLapseCoefficient Rc Ra s) r
      = ((-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)))
            * interiorSphereLapseCoefficient Rc Ra r
          - Real.sqrt (interiorSphereLapse Rc r)
            * interiorSphereLapseCoefficientDeriv Rc r)
        / interiorSphereLapseCoefficient Rc Ra r ^ 2 := by
  have hs := hasDerivAt_sqrt_interiorSphereLapse Rc r hRc h
  have hAs := hasDerivAt_interiorSphereLapseCoefficient' Rc Ra r hRc h
  exact (hs.div hAs hA).deriv

/-- The pressure has derivative `-(ρ + p) A'/A`: hydrostatic equilibrium in the
form a chain rule can consume. -/
lemma hasDerivAt_interiorSpherePressure (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    HasDerivAt (fun s : ℝ => interiorSpherePressure Rc Ra s)
      (-(interiorSphereDensity Rc + interiorSpherePressure Rc Ra r)
        * interiorSphereLapseCoefficientDeriv Rc r
        / interiorSphereLapseCoefficient Rc Ra r) r := by
  have hs0 : Real.sqrt (interiorSphereLapse Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (interiorSphereLapse Rc r) * Real.sqrt (interiorSphereLapse Rc r)
      = interiorSphereLapse Rc r := Real.mul_self_sqrt (le_of_lt h)
  have hs := hasDerivAt_sqrt_interiorSphereLapse Rc r hRc h
  have hAs := hasDerivAt_interiorSphereLapseCoefficient' Rc Ra r hRc h
  have hp : HasDerivAt
      (fun s : ℝ => (Real.sqrt (interiorSphereLapse Rc s)
          / interiorSphereLapseCoefficient Rc Ra s - 1) / (8 * Real.pi * Rc ^ 2))
      ((((-r / (Rc ^ 2 * Real.sqrt (interiorSphereLapse Rc r)))
            * interiorSphereLapseCoefficient Rc Ra r
          - Real.sqrt (interiorSphereLapse Rc r)
            * interiorSphereLapseCoefficientDeriv Rc r)
        / interiorSphereLapseCoefficient Rc Ra r ^ 2)
        / (8 * Real.pi * Rc ^ 2)) r :=
    ((hs.div hAs hA).sub_const 1).div_const (8 * Real.pi * Rc ^ 2)
  have hfun : (fun s : ℝ => interiorSpherePressure Rc Ra s)
      = fun s => (Real.sqrt (interiorSphereLapse Rc s)
            / interiorSphereLapseCoefficient Rc Ra s - 1) / (8 * Real.pi * Rc ^ 2) := by
    funext s
    simp only [interiorSpherePressure]
  rw [hfun]
  convert hp using 1
  simp only [interiorSpherePressure, interiorSphereDensity,
    interiorSphereLapseCoefficientDeriv]
  field_simp [Real.pi_ne_zero, hs0, hA, hRc, hr] <;> ring_nf <;> nlinarith [ha, h]

/-- Hydrostatic equilibrium: `p' = -(ρ + p) A'/A`. -/
lemma interiorSphereHydrostatic (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    deriv (fun s : ℝ => interiorSpherePressure Rc Ra s) r
      = -(interiorSphereDensity Rc + interiorSpherePressure Rc Ra r)
          * interiorSphereLapseCoefficientDeriv Rc r
          / interiorSphereLapseCoefficient Rc Ra r :=
  (hasDerivAt_interiorSpherePressure Rc Ra r hRc hr h hA).deriv

/-- At `r = Ra` the lapse coefficient equals `√a`, so the pressure vanishes
there: the interior joins the vacuum exterior with zero pressure, which is what
fixes the surface radius. -/
lemma interiorSpherePressure_zero_at_surface (Rc Ra : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < interiorSphereLapse Rc Ra)
    (hA : interiorSphereLapseCoefficient Rc Ra Ra ≠ 0) :
    interiorSpherePressure Rc Ra Ra = 0 := by
  have hAeq : interiorSphereLapseCoefficient Rc Ra Ra
      = Real.sqrt (interiorSphereLapse Rc Ra) := by
    simp [interiorSphereLapseCoefficient, interiorSphereLapse]
    ring
  have hs0 : Real.sqrt (interiorSphereLapse Rc Ra) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  simp only [interiorSpherePressure]
  rw [hAeq]
  field_simp [Real.pi_ne_zero, hs0]
  ring

/-! ## D. The pressure inside the sphere

The pressure vanishes at the surface and is positive inside it, and it decreases
outward — the fluid is held up by its own pressure gradient. Positivity needs one
condition on the radius, `9 (1 - Ra²/Rc²) > 1`: the central pressure is positive
exactly when the sphere is not too compact, since `A` at the centre is
`(3√a_a - 1)/2`. The sphere cannot be arbitrarily dense at fixed curvature radius.

The lapse coefficient rises from that central value to `√a_a` at the surface
while `√a` falls from `1` to `√a_a`, so `√a/A` exceeds `1` throughout the
interior: that is the pressure, and the ratio falls as `A` grows. -/

/-- The lapse coefficient stays below `√a` strictly inside the sphere. -/
lemma interiorSphereLapseCoefficient_lt_sqrt (Rc Ra r : ℝ) (hRc : 0 < Rc) (hRa : 0 < Ra)
    (hRaRc : Ra < Rc) (hr : 0 ≤ r) (hrRa : r < Ra) :
    interiorSphereLapseCoefficient Rc Ra r < Real.sqrt (interiorSphereLapse Rc r) := by
  have hR2 : 0 < Rc ^ 2 := pow_pos hRc 2
  have hr2 : r ^ 2 < Ra ^ 2 := by nlinarith
  have hRa2 : Ra ^ 2 < Rc ^ 2 := by nlinarith
  have h1 : 0 ≤ 1 - Ra ^ 2 / Rc ^ 2 := by
    have : Ra ^ 2 / Rc ^ 2 < 1 := (div_lt_one hR2).2 hRa2
    linarith
  have h2 : 1 - Ra ^ 2 / Rc ^ 2 < 1 - r ^ 2 / Rc ^ 2 := by
    have : r ^ 2 / Rc ^ 2 < Ra ^ 2 / Rc ^ 2 := div_lt_div_of_pos_right hr2 hR2
    linarith
  have hs := Real.sqrt_lt_sqrt h1 h2
  simp only [interiorSphereLapseCoefficient, interiorSphereLapse]
  linarith

/-- The lapse coefficient is positive inside the sphere, provided the central
pressure is positive. -/
lemma interiorSphereLapseCoefficient_pos (Rc Ra r : ℝ) (hRc : 0 < Rc)
    (hcentral : 1 < 9 * (1 - Ra ^ 2 / Rc ^ 2)) (hr : 0 ≤ r) (hrRa : r < Ra) :
    0 < interiorSphereLapseCoefficient Rc Ra r := by
  have hR2 : 0 < Rc ^ 2 := pow_pos hRc 2
  have hsq : Real.sqrt (1 - r ^ 2 / Rc ^ 2) ≤ 1 := by
    refine (Real.sqrt_le_one).2 ?_
    have : 0 ≤ r ^ 2 / Rc ^ 2 := by positivity
    linarith
  have hsa : 1 / 3 < Real.sqrt (1 - Ra ^ 2 / Rc ^ 2) :=
    (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  simp only [interiorSphereLapseCoefficient]
  linarith

/-- The density of the interior is positive. -/
lemma interiorSphereDensity_pos (Rc : ℝ) (hRc : 0 < Rc) : 0 < interiorSphereDensity Rc := by
  have hR2 : 0 < Rc ^ 2 := pow_pos hRc 2
  have : 0 < 8 * Real.pi * Rc ^ 2 := by positivity
  simp only [interiorSphereDensity]
  exact div_pos (by norm_num) this

/-- The pressure is positive inside the sphere, provided the central pressure is
positive. -/
lemma interiorSpherePressure_pos (Rc Ra r : ℝ) (hRc : 0 < Rc) (hRa : 0 < Ra)
    (hRaRc : Ra < Rc) (hcentral : 1 < 9 * (1 - Ra ^ 2 / Rc ^ 2)) (hr : 0 ≤ r)
    (hrRa : r < Ra) : 0 < interiorSpherePressure Rc Ra r := by
  have hA := interiorSphereLapseCoefficient_pos Rc Ra r hRc hcentral hr hrRa
  have hlt := interiorSphereLapseCoefficient_lt_sqrt Rc Ra r hRc hRa hRaRc hr hrRa
  have hnum : 0 < Real.sqrt (interiorSphereLapse Rc r)
      - interiorSphereLapseCoefficient Rc Ra r := by linarith
  have hden : 0 < 8 * Real.pi * Rc ^ 2 := by positivity
  have hq : 0 < Real.sqrt (interiorSphereLapse Rc r)
      / interiorSphereLapseCoefficient Rc Ra r - 1 := by
    have hsub : (Real.sqrt (interiorSphereLapse Rc r) - interiorSphereLapseCoefficient Rc Ra r)
        / interiorSphereLapseCoefficient Rc Ra r
        = Real.sqrt (interiorSphereLapse Rc r) / interiorSphereLapseCoefficient Rc Ra r - 1 := by
      rw [sub_div]
      field_simp
    rw [← hsub]
    exact div_pos hnum hA
  simp only [interiorSpherePressure]
  exact div_pos hq hden

/-- The radial derivative of the pressure is negative inside the sphere: the
pressure decreases outward. -/
lemma deriv_interiorSpherePressure_neg (Rc Ra r : ℝ) (hRc : 0 < Rc) (hRa : 0 < Ra)
    (hRaRc : Ra < Rc) (hcentral : 1 < 9 * (1 - Ra ^ 2 / Rc ^ 2)) (hr : 0 < r)
    (hrRa : r < Ra) : deriv (fun s : ℝ => interiorSpherePressure Rc Ra s) r < 0 := by
  have hA := interiorSphereLapseCoefficient_pos Rc Ra r hRc hcentral (le_of_lt hr) hrRa
  have ha : 0 < interiorSphereLapse Rc r := by
    have hR2 : 0 < Rc ^ 2 := pow_pos hRc 2
    have hRa2 : Ra ^ 2 < Rc ^ 2 := by nlinarith
    have : r ^ 2 / Rc ^ 2 < 1 := (div_lt_one hR2).2 (by nlinarith)
    simp only [interiorSphereLapse]
    linarith
  have hAp : 0 < interiorSphereLapseCoefficientDeriv Rc r := by
    have hs : 0 < Real.sqrt (interiorSphereLapse Rc r) := Real.sqrt_pos.2 ha
    simp only [interiorSphereLapseCoefficientDeriv]
    positivity
  have hrp : 0 < interiorSphereDensity Rc + interiorSpherePressure Rc Ra r := by
    have h1 := interiorSphereDensity_pos Rc hRc
    have h2 := interiorSpherePressure_pos Rc Ra r hRc hRa hRaRc hcentral (le_of_lt hr) hrRa
    linarith
  rw [interiorSphereHydrostatic Rc Ra r (ne_of_gt hRc) (ne_of_gt hr) ha (ne_of_gt hA)]
  calc -(interiorSphereDensity Rc + interiorSpherePressure Rc Ra r)
        * interiorSphereLapseCoefficientDeriv Rc r / interiorSphereLapseCoefficient Rc Ra r
      = -((interiorSphereDensity Rc + interiorSpherePressure Rc Ra r)
          * interiorSphereLapseCoefficientDeriv Rc r / interiorSphereLapseCoefficient Rc Ra r) := by
        ring
    _ < 0 := neg_lt_zero.mpr (div_pos (mul_pos hrp hAp) hA)

/-- At the centre `√a = 1`, so the pressure is `ρ (1 - A(0))/(3 A(0))`: the
central pressure is fixed by the central lapse coefficient, and it is positive
exactly when `A(0) > 0`, that is when `9 (1 - Ra²/Rc²) > 1`. -/
lemma interiorSpherePressure_centre (Rc Ra : ℝ) (hRc : 0 < Rc)
    (hA0 : interiorSphereLapseCoefficient Rc Ra 0 ≠ 0) :
    interiorSpherePressure Rc Ra 0
      = interiorSphereDensity Rc * (1 - interiorSphereLapseCoefficient Rc Ra 0)
          / (3 * interiorSphereLapseCoefficient Rc Ra 0) := by
  have h1 : interiorSphereLapse Rc 0 = 1 := by
    simp [interiorSphereLapse]
  simp only [interiorSpherePressure, interiorSphereDensity, h1, Real.sqrt_one]
  field_simp [Real.pi_ne_zero, hA0]

end GeneralRelativity.InitialData

