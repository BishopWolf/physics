/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.InteriorSphereConnection
public import Gravitation.InteriorSphereFieldEquations

/-!

# Conservation of the interior stress-energy tensor and the Bianchi identity

## i. Overview

The field equations of the constant-density interior were verified component by
component in `Gravitation.InteriorSphereFieldEquations`; the pressure was then
shown to satisfy `p' = -(ρ+p)A'/A`, the conservation equation of a fluid at
rest. Here that is put in tensor form: the stress-energy tensor is raised with
the inverse metric, and the coordinate divergence `∇_μ T^{μν}` is defined from
the Christoffel table and shown to vanish at all four components.

Only the radial component carries content. The time component is the statement
that nothing depends on `t`, the two angular components cancel between the
`sin θ` derivative of `g^{φφ}` and the `Γ^φ_{θθ}` term, and the radial component
is hydrostatic equilibrium multiplied by the inverse metric.

The same machinery raises the Einstein tensor. Because the field equations hold
component by component, `G^{ij} = 8π T^{ij}` is an identity of fields near a
regular point, not merely a pointwise one, and the divergence of the Einstein
tensor inherits the vanishing of the divergence of the stress-energy tensor:
the contracted Bianchi identity `∇_μ G^{μν} = 0` holds for the interior.

## ii. Key results

* `interiorSphereVelocityUp`, `interiorSphereStressEnergyUp` : the fluid with a
  raised index.
* `interiorSphereStressEnergyUp_tt`, `_rr`, `_thth`, `_phph` : its components.
* `coordDeriv` : the derivative with respect to one coordinate.
* `interiorSphereDivergence` : `∇_μ T^{μν}`.
* `interiorSphereDivergence_zero_t`, `_r`, `_th`, `_ph` : its four components.
* `interiorSphereDivergence_eq_zero` : it vanishes at every `ν`.
* `interiorSphereEinsteinUp`, `interiorSphereEinsteinUpChart` : the Einstein
  tensor with both indices raised, as a component and as a field.
* `interiorSphereEinsteinUp_tt`, `_rr`, `_thth`, `_phph`, `interiorSphereEinsteinUp_eq` :
  the raised field equations `G^{ij} = 8π T^{ij}` at all sixteen index pairs.
* `interiorSphereBianchi` : `∇_μ G^{μν} = 0`.

## iii. Table of contents

- A. The tensor with upper indices
- B. Its components
- C. The coordinate divergence
- D. Conservation
- E. The Einstein tensor with upper indices
- F. The contracted Bianchi identity

## iv. References

* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of
  Fluid*, Phys. Rev. 55 (1939), 364-373. [ref: Tolman1939, pp. 364-373]

-/

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix
open scoped BigOperators

-- The simp sets below are wider than each step needs: the Christoffel table is
-- cited by name as a whole so that the sums reduce uniformly, and some entries
-- are never reached. Silenced here rather than trimmed per step.
set_option linter.unusedSimpArgs false

/-! ## A. The tensor with upper indices -/

/-- The four-velocity of the fluid at rest with an upper index: `u^t = 1/A`,
because `u_t = -A` and `g^{tt} = -1/A²`. -/
noncomputable def interiorSphereVelocityUp (Rc Ra r : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then (interiorSphereLapseCoefficient Rc Ra r)⁻¹ else 0

/-- `u^t = 1/A`. -/
lemma interiorSphereVelocityUp_zero (Rc Ra r : ℝ) :
    interiorSphereVelocityUp Rc Ra r 0 = (interiorSphereLapseCoefficient Rc Ra r)⁻¹ := by
  simp [interiorSphereVelocityUp]

/-- `u^i = 0` for the spatial indices. -/
lemma interiorSphereVelocityUp_eq_zero (Rc Ra r : ℝ) {i : Fin 4} (h : i ≠ 0) :
    interiorSphereVelocityUp Rc Ra r i = 0 := by
  simp [interiorSphereVelocityUp, h]

/-- The stress-energy tensor of the fluid with upper indices,
`T^{ij} = (ρ + p) u^i u^j + p g^{ij}`. -/
noncomputable def interiorSphereStressEnergyUp (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  (interiorSphereDensity Rc + interiorSpherePressure Rc Ra r)
      * interiorSphereVelocityUp Rc Ra r i * interiorSphereVelocityUp Rc Ra r j
    + interiorSpherePressure Rc Ra r * interiorSphereMetricInv Rc Ra t r θ φ i j

/-! ## B. Its components -/

/-- `T^{tt} = ρ/A²`. -/
lemma interiorSphereStressEnergyUp_tt (Rc Ra t r θ φ : ℝ)
    (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0) :
    interiorSphereStressEnergyUp Rc Ra t r θ φ 0 0
      = interiorSphereDensity Rc / interiorSphereLapseCoefficient Rc Ra r ^ 2 := by
  have hA2 : interiorSphereLapseCoefficient Rc Ra r ^ 2 ≠ 0 := pow_ne_zero 2 hA
  simp only [interiorSphereStressEnergyUp, interiorSphereVelocityUp_zero,
    interiorSphereMetricInv_tt]
  field_simp
  ring

/-- `T^{rr} = p (1 - r²/Rc²)`. -/
lemma interiorSphereStressEnergyUp_rr (Rc Ra t r θ φ : ℝ) :
    interiorSphereStressEnergyUp Rc Ra t r θ φ 1 1
      = interiorSpherePressure Rc Ra r * (1 - r ^ 2 / Rc ^ 2) := by
  simp [interiorSphereStressEnergyUp, interiorSphereVelocityUp, interiorSphereMetricInv]

/-- `T^{θθ} = p/r²`. -/
lemma interiorSphereStressEnergyUp_thth (Rc Ra t r θ φ : ℝ) :
    interiorSphereStressEnergyUp Rc Ra t r θ φ 2 2
      = interiorSpherePressure Rc Ra r * (r ^ 2)⁻¹ := by
  simp [interiorSphereStressEnergyUp, interiorSphereVelocityUp, interiorSphereMetricInv]

/-- `T^{φφ} = p/(r² sin²θ)`. -/
lemma interiorSphereStressEnergyUp_phph (Rc Ra t r θ φ : ℝ) :
    interiorSphereStressEnergyUp Rc Ra t r θ φ 3 3
      = interiorSpherePressure Rc Ra r * (r ^ 2 * Real.sin θ ^ 2)⁻¹ := by
  simp [interiorSphereStressEnergyUp, interiorSphereVelocityUp, interiorSphereMetricInv]

/-- The stress-energy tensor is diagonal in these coordinates, because the
fluid is at rest. -/
lemma interiorSphereStressEnergyUp_eq_zero (Rc Ra t r θ φ : ℝ) {i j : Fin 4}
    (h : i ≠ j) : interiorSphereStressEnergyUp Rc Ra t r θ φ i j = 0 := by
  have hg : interiorSphereMetricInv Rc Ra t r θ φ i j = 0 :=
    interiorSphereMetricInv_eq_zero Rc Ra t r θ φ h
  rw [interiorSphereStressEnergyUp, hg, mul_zero, add_zero]
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by
      intro h0
      exact h (by rw [hi, h0])
    simp [interiorSphereVelocityUp, hi, hj]
  · simp [interiorSphereVelocityUp, hi]

/-! ## C. The coordinate divergence -/

/-- The raised stress-energy tensor as a field on the coordinate chart. -/
noncomputable def interiorSphereStressEnergyUpChart (Rc Ra : ℝ) (x : Fin 4 → ℝ)
    (i j : Fin 4) : ℝ :=
  interiorSphereStressEnergyUp Rc Ra (x 0) (x 1) (x 2) (x 3) i j

/-- The coordinate divergence `∇_μ T^{μν}` of a tensor field with a given
connection, `∂_μ T^{μν} + Γ^μ_{μλ} T^{λν} + Γ^ν_{μλ} T^{μλ}`, with the partial
derivatives taken with `CoordinateCurvature.coordDeriv`. -/
noncomputable def chartDivergence (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  (∑ μ : Fin 4, CoordinateCurvature.coordDeriv μ (fun y => T y μ ν) x)
    + (∑ μ : Fin 4, ∑ k : Fin 4, Γ μ μ k * T x k ν)
    + (∑ μ : Fin 4, ∑ k : Fin 4, Γ ν μ k * T x μ k)

/-- The divergence is linear in the tensor field. -/
lemma chartDivergence_const_mul (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) (c : ℝ) :
    chartDivergence Γ (fun y i j => c * T y i j) x ν
      = c * chartDivergence Γ T x ν := by
  simp only [chartDivergence, CoordinateCurvature.coordDeriv_const_mul, mul_add,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]

/-- The coordinate divergence of the raised stress-energy tensor. -/
noncomputable def interiorSphereDivergence (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  chartDivergence (fun i j k => interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) i j k)
    (fun y i j => interiorSphereStressEnergyUpChart Rc Ra y i j) x ν

/-- A field that vanishes identically has zero coordinate derivative. -/
lemma coordDeriv_of_forall_zero {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {μ : Fin 4}
    (h : ∀ y, f y = 0) : CoordinateCurvature.coordDeriv μ f x = 0 :=
  CoordinateCurvature.coordDeriv_const_slice μ 0 fun _ => h _

/-- A field that does not depend on the coordinate has zero coordinate derivative. -/
lemma coordDeriv_of_const_slice {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {μ : Fin 4}
    (h : ∀ s, f (Function.update x μ s) = f x) : CoordinateCurvature.coordDeriv μ f x = 0 :=
  CoordinateCurvature.coordDeriv_const_slice μ (f x) h

/-- Because the tensor is diagonal, the second Christoffel sum collapses to a
single term. -/
lemma sum_christoffel_mul (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    (∑ μ : Fin 4, ∑ k : Fin 4,
        interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ k
          * interiorSphereStressEnergyUpChart Rc Ra x k ν)
      = (∑ μ : Fin 4, interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ ν)
          * interiorSphereStressEnergyUpChart Rc Ra x ν ν := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h := Finset.sum_eq_single (s := Finset.univ) (f := fun k : Fin 4 =>
      interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ k
        * interiorSphereStressEnergyUpChart Rc Ra x k ν) ν ?_ ?_
  · rw [h]
  · intro k _ hk
    simp only [interiorSphereStressEnergyUpChart]
    rw [interiorSphereStressEnergyUp_eq_zero Rc Ra (x 0) (x 1) (x 2) (x 3) hk, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ ν) hmem

/-- Because the tensor is diagonal, the third Christoffel sum collapses to one
term per index. -/
lemma sum_christoffel_mul_diag (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    (∑ μ : Fin 4, ∑ k : Fin 4,
        interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ k
          * interiorSphereStressEnergyUpChart Rc Ra x μ k)
      = ∑ μ : Fin 4, interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ μ
          * interiorSphereStressEnergyUpChart Rc Ra x μ μ := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine Finset.sum_eq_single (s := Finset.univ) (f := fun k : Fin 4 =>
    interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ k
      * interiorSphereStressEnergyUpChart Rc Ra x μ k) μ ?_ ?_
  · intro k _ hk
    simp only [interiorSphereStressEnergyUpChart]
    rw [interiorSphereStressEnergyUp_eq_zero Rc Ra (x 0) (x 1) (x 2) (x 3) (Ne.symm hk),
      mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ μ) hmem

/-- The divergence with the two Christoffel sums collapsed against the diagonal
tensor. -/
lemma interiorSphereDivergence_eq (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    interiorSphereDivergence Rc Ra x ν
      = (∑ μ : Fin 4, CoordinateCurvature.coordDeriv μ
            (fun y => interiorSphereStressEnergyUpChart Rc Ra y μ ν) x)
        + (∑ μ : Fin 4, interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ ν)
            * interiorSphereStressEnergyUpChart Rc Ra x ν ν
        + ∑ μ : Fin 4, interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ μ
            * interiorSphereStressEnergyUpChart Rc Ra x μ μ := by
  rw [interiorSphereDivergence, chartDivergence, sum_christoffel_mul,
    sum_christoffel_mul_diag]

/-- The time component of the divergence vanishes: the fluid is static. -/
lemma interiorSphereDivergence_zero_t (Rc Ra : ℝ) (x : Fin 4 → ℝ) :
    interiorSphereDivergence Rc Ra x 0 = 0 := by
  rw [interiorSphereDivergence_eq]
  simp [Fin.sum_univ_four, interiorSphereChristoffel_t_tt,
    interiorSphereChristoffel_1_10, interiorSphereChristoffel_2_20,
    interiorSphereChristoffel_3_30, interiorSphereChristoffel_0_11,
    interiorSphereChristoffel_t_thth, interiorSphereChristoffel_0_33,
    interiorSphereStressEnergyUpChart, interiorSphereStressEnergyUp,
    interiorSphereVelocityUp, interiorSphereMetricInv,
    coordDeriv_of_forall_zero, coordDeriv_of_const_slice, Function.update]

/-- The `θ` component of the divergence vanishes: the `cot θ` of `Γ^φ_{φθ}` is
cancelled by `Γ^θ_{φφ}`. -/
lemma interiorSphereDivergence_zero_th (Rc Ra : ℝ) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hsin : Real.sin (x 2) ≠ 0) :
    interiorSphereDivergence Rc Ra x 2 = 0 := by
  rw [interiorSphereDivergence_eq]
  simp only [Fin.sum_univ_four]
  simp [interiorSphereChristoffel_t_tt, interiorSphereChristoffel_0_02,
    interiorSphereChristoffel_1_12, interiorSphereChristoffel_th_thth,
    interiorSphereChristoffel_ph_phth, interiorSphereChristoffel_2_00,
    interiorSphereChristoffel_2_11, interiorSphereChristoffel_th_phph,
    interiorSphereStressEnergyUpChart, interiorSphereStressEnergyUp,
    interiorSphereVelocityUp, interiorSphereMetricInv,
    coordDeriv_of_forall_zero, coordDeriv_of_const_slice, Function.update,
    hr, hsin]
  field_simp [hr, hsin]
  ring

/-- The `φ` component of the divergence vanishes: nothing depends on `φ` and
`Γ^φ_{θθ}` vanishes. -/
lemma interiorSphereDivergence_zero_ph (Rc Ra : ℝ) (x : Fin 4 → ℝ) :
    interiorSphereDivergence Rc Ra x 3 = 0 := by
  rw [interiorSphereDivergence_eq]
  simp only [Fin.sum_univ_four]
  simp [interiorSphereChristoffel_0_03, interiorSphereChristoffel_1_13,
    interiorSphereChristoffel_th_thph, interiorSphereChristoffel_ph_phph,
    interiorSphereChristoffel_3_00, interiorSphereChristoffel_3_11,
    interiorSphereChristoffel_ph_thth,
    interiorSphereStressEnergyUpChart, interiorSphereStressEnergyUp,
    interiorSphereVelocityUp, interiorSphereMetricInv,
    coordDeriv_of_forall_zero, coordDeriv_of_const_slice, Function.update]

/-- The radial component of the divergence vanishes: this is hydrostatic
equilibrium, `p' + (ρ + p) A'/A = 0`, written in the index-free form. -/
lemma interiorSphereDivergence_zero_r (Rc Ra : ℝ) (x : Fin 4 → ℝ) (hRc : Rc ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (h : 0 < interiorSphereLapse Rc (x 1))
    (hA : interiorSphereLapseCoefficient Rc Ra (x 1) ≠ 0) :
    interiorSphereDivergence Rc Ra x 1 = 0 := by
  have ha : Real.sqrt (interiorSphereLapse Rc (x 1))
      * Real.sqrt (interiorSphereLapse Rc (x 1)) = interiorSphereLapse Rc (x 1) :=
    Real.mul_self_sqrt (le_of_lt h)
  have hslice : (fun s : ℝ =>
        interiorSphereStressEnergyUpChart Rc Ra (Function.update x 1 s) 1 1)
      = fun s : ℝ => interiorSpherePressure Rc Ra s * (1 - s ^ 2 / Rc ^ 2) := by
    funext s
    simp [interiorSphereStressEnergyUpChart, interiorSphereStressEnergyUp,
      interiorSphereVelocityUp, interiorSphereMetricInv, Function.update]
  have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / Rc ^ 2) (-(2 * x 1) / Rc ^ 2) (x 1) := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * (x 1) ^ 1) (x 1) := hasDerivAt_pow 2 (x 1)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / Rc ^ 2) (2 * (x 1) ^ 1 / Rc ^ 2) (x 1) :=
      h1.div_const (Rc ^ 2)
    have h3 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / Rc ^ 2)
        (0 - 2 * (x 1) ^ 1 / Rc ^ 2) (x 1) :=
      (hasDerivAt_const (c := (1 : ℝ)) (x := x 1)).sub h2
    convert h3 using 1
    ring
  have hprod : HasDerivAt
      (fun s : ℝ => interiorSpherePressure Rc Ra s * (1 - s ^ 2 / Rc ^ 2))
      (-(interiorSphereDensity Rc + interiorSpherePressure Rc Ra (x 1))
          * interiorSphereLapseCoefficientDeriv Rc (x 1)
          / interiorSphereLapseCoefficient Rc Ra (x 1) * (1 - (x 1) ^ 2 / Rc ^ 2)
        + interiorSpherePressure Rc Ra (x 1) * (-(2 * x 1) / Rc ^ 2)) (x 1) :=
    (hasDerivAt_interiorSpherePressure Rc Ra (x 1) hRc hr h hA).mul hsq
  have hcoord : CoordinateCurvature.coordDeriv 1
      (fun y => interiorSphereStressEnergyUpChart Rc Ra y 1 1) x
      = -(interiorSphereDensity Rc + interiorSpherePressure Rc Ra (x 1))
          * interiorSphereLapseCoefficientDeriv Rc (x 1)
          / interiorSphereLapseCoefficient Rc Ra (x 1) * (1 - (x 1) ^ 2 / Rc ^ 2)
        + interiorSpherePressure Rc Ra (x 1) * (-(2 * x 1) / Rc ^ 2) := by
    refine CoordinateCurvature.coordDeriv_of_hasDerivAt 1 ?_
    exact hslice.symm ▸ hprod
  have hd0 : CoordinateCurvature.coordDeriv 0
      (fun y => interiorSphereStressEnergyUpChart Rc Ra y 0 1) x = 0 :=
    coordDeriv_of_forall_zero fun y => by
      simp only [interiorSphereStressEnergyUpChart]
      exact interiorSphereStressEnergyUp_eq_zero Rc Ra (y 0) (y 1) (y 2) (y 3)
        (by decide : (0 : Fin 4) ≠ 1)
  have hd2 : CoordinateCurvature.coordDeriv 2
      (fun y => interiorSphereStressEnergyUpChart Rc Ra y 2 1) x = 0 :=
    coordDeriv_of_forall_zero fun y => by
      simp only [interiorSphereStressEnergyUpChart]
      exact interiorSphereStressEnergyUp_eq_zero Rc Ra (y 0) (y 1) (y 2) (y 3)
        (by decide : (2 : Fin 4) ≠ 1)
  have hd3 : CoordinateCurvature.coordDeriv 3
      (fun y => interiorSphereStressEnergyUpChart Rc Ra y 3 1) x = 0 :=
    coordDeriv_of_forall_zero fun y => by
      simp only [interiorSphereStressEnergyUpChart]
      exact interiorSphereStressEnergyUp_eq_zero Rc Ra (y 0) (y 1) (y 2) (y 3)
        (by decide : (3 : Fin 4) ≠ 1)
  rw [interiorSphereDivergence_eq, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  rw [hcoord, hd0, hd2, hd3]
  simp only [interiorSphereStressEnergyUpChart]
  rw [interiorSphereStressEnergyUp_tt Rc Ra (x 0) (x 1) (x 2) (x 3) hA,
    interiorSphereStressEnergyUp_rr, interiorSphereStressEnergyUp_thth,
    interiorSphereStressEnergyUp_phph]
  rw [interiorSphereChristoffel_t_tr Rc Ra (x 0) (x 1) (x 2) (x 3) hRc h hA,
    interiorSphereChristoffel_r_rr Rc Ra (x 0) (x 1) (x 2) (x 3) hRc h,
    interiorSphereChristoffel_th_thr Rc Ra (x 0) (x 1) (x 2) (x 3) hr,
    interiorSphereChristoffel_ph_phr Rc Ra (x 0) (x 1) (x 2) (x 3) hr hsin,
    interiorSphereChristoffel_r_tt Rc Ra (x 0) (x 1) (x 2) (x 3) hRc h,
    interiorSphereChristoffel_r_thth Rc Ra (x 0) (x 1) (x 2) (x 3),
    interiorSphereChristoffel_r_phph Rc Ra (x 0) (x 1) (x 2) (x 3)]
  have hpos : 0 < 1 - (x 1) ^ 2 / Rc ^ 2 := by
    simpa [interiorSphereLapse] using h
  have ha' : Real.sqrt (1 - (x 1) ^ 2 / Rc ^ 2)
      * Real.sqrt (1 - (x 1) ^ 2 / Rc ^ 2) = 1 - (x 1) ^ 2 / Rc ^ 2 := by
    simpa [interiorSphereLapse] using ha
  simp only [interiorSpherePressure, interiorSphereDensity, interiorSphereLapse,
    interiorSphereLapseCoefficientDeriv]
  set t := Real.sqrt (1 - (x 1) ^ 2 / Rc ^ 2) with ht
  have ht2 : t ^ 2 = 1 - (x 1) ^ 2 / Rc ^ 2 := by
    rw [pow_two]
    exact ha'
  have ht0 : t ≠ 0 := by
    have htpos : 0 < t := by
      rw [ht]
      exact Real.sqrt_pos.2 hpos
    exact ne_of_gt htpos
  have hRc2 : 0 < Rc ^ 2 := by simpa [pow_two] using mul_self_pos.mpr hRc
  have hx2 : (x 1) ^ 2 < Rc ^ 2 := by
    have hlt : (x 1) ^ 2 / Rc ^ 2 < 1 := by linarith [hpos]
    exact (div_lt_one hRc2).1 hlt
  have hR2 : Rc ^ 2 - (x 1) ^ 2 ≠ 0 := by nlinarith [hx2]
  have hR2' : -(x 1) ^ 2 + Rc ^ 2 ≠ 0 := by
    simpa [sub_eq_add_neg, add_comm] using hR2
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin, hpos, ht0, hR2, hR2']
  ring_nf

/-- The divergence of the interior stress-energy tensor vanishes at every
component: `∇_μ T^{μν} = 0`. Only the radial component carries content, and
there it is hydrostatic equilibrium. -/
lemma interiorSphereDivergence_eq_zero (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4)
    (hRc : Rc ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (h : 0 < interiorSphereLapse Rc (x 1))
    (hA : interiorSphereLapseCoefficient Rc Ra (x 1) ≠ 0) :
    interiorSphereDivergence Rc Ra x ν = 0 := by
  fin_cases ν
  · exact interiorSphereDivergence_zero_t Rc Ra x
  · exact interiorSphereDivergence_zero_r Rc Ra x hRc hr hsin h hA
  · exact interiorSphereDivergence_zero_th Rc Ra x hr hsin
  · exact interiorSphereDivergence_zero_ph Rc Ra x

/-! ## E. The Einstein tensor with upper indices -/

/-- The Einstein tensor with both indices raised,
`G^{ij} = g^{iα} g^{jβ} G_{αβ}`. -/
noncomputable def interiorSphereEinsteinUp (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4,
    interiorSphereMetricInv Rc Ra t r θ φ i α * interiorSphereMetricInv Rc Ra t r θ φ j β
      * interiorSphereEinstein Rc Ra t r θ φ α β

/-- With the inverse metric diagonal, the raised tensor on the diagonal is the
square of the inverse entry times the lower component. -/
lemma interiorSphereEinsteinUp_diag (Rc Ra t r θ φ : ℝ) (i : Fin 4) :
    interiorSphereEinsteinUp Rc Ra t r θ φ i i
      = interiorSphereMetricInv Rc Ra t r θ φ i i * interiorSphereMetricInv Rc Ra t r θ φ i i
          * interiorSphereEinstein Rc Ra t r θ φ i i := by
  rw [interiorSphereEinsteinUp]
  rw [show (∑ α : Fin 4, ∑ β : Fin 4,
        interiorSphereMetricInv Rc Ra t r θ φ i α * interiorSphereMetricInv Rc Ra t r θ φ i β
          * interiorSphereEinstein Rc Ra t r θ φ α β)
      = ∑ β : Fin 4, interiorSphereMetricInv Rc Ra t r θ φ i i
          * interiorSphereMetricInv Rc Ra t r θ φ i β
          * interiorSphereEinstein Rc Ra t r θ φ i β from by
    refine Finset.sum_eq_single i ?_ ?_
    · intro α _ hα
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [interiorSphereMetricInv_eq_zero Rc Ra t r θ φ (Ne.symm hα)]
      ring
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem]
  rw [show (∑ β : Fin 4, interiorSphereMetricInv Rc Ra t r θ φ i i
        * interiorSphereMetricInv Rc Ra t r θ φ i β * interiorSphereEinstein Rc Ra t r θ φ i β)
      = interiorSphereMetricInv Rc Ra t r θ φ i i * interiorSphereMetricInv Rc Ra t r θ φ i i
          * interiorSphereEinstein Rc Ra t r θ φ i i from by
    refine Finset.sum_eq_single i ?_ ?_
    · intro β _ hβ
      rw [interiorSphereMetricInv_eq_zero Rc Ra t r θ φ (Ne.symm hβ), mul_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem]

/-- Off the diagonal the raised Einstein tensor vanishes, as it must: the metric
and the Einstein tensor are both diagonal. -/
lemma interiorSphereEinsteinUp_eq_zero (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    interiorSphereEinsteinUp Rc Ra t r θ φ i j = 0 := by
  rw [interiorSphereEinsteinUp]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
  by_cases hα : α = i
  · by_cases hβ : β = j
    · subst hα
      subst hβ
      rw [interiorSphereEinstein_eq_zero Rc Ra t r θ φ hRc hr h hA hsin hij, mul_zero]
    · rw [interiorSphereMetricInv_eq_zero Rc Ra t r θ φ (Ne.symm hβ), mul_zero, zero_mul]
  · rw [interiorSphereMetricInv_eq_zero Rc Ra t r θ φ (Ne.symm hα)]
    ring

/-- `G^{tt} = 3/(A² R_c²)`: the raised time-time component of the field
equations. -/
lemma interiorSphereEinsteinUp_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinsteinUp Rc Ra t r θ φ 0 0
      = 8 * Real.pi * interiorSphereStressEnergyUp Rc Ra t r θ φ 0 0 := by
  rw [interiorSphereEinsteinUp_diag, interiorSphereMetricInv_tt,
    interiorSphereEinstein_tt Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereStressEnergyUp_tt Rc Ra t r θ φ hA, interiorSphereDensity]
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin]

/-- `G^{rr} = 8πp a`: the raised radial component of the field equations. -/
lemma interiorSphereEinsteinUp_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinsteinUp Rc Ra t r θ φ 1 1
      = 8 * Real.pi * interiorSphereStressEnergyUp Rc Ra t r θ φ 1 1 := by
  rw [interiorSphereEinsteinUp_diag, interiorSphereMetricInv_rr,
    interiorSphereEinstein_rr Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereStressEnergyUp_rr, interiorSpherePressure]
  simp only [interiorSphereLapse]
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin]

/-- `G^{θθ} = 8πp/r²`: the raised angular component of the field equations. -/
lemma interiorSphereEinsteinUp_thth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinsteinUp Rc Ra t r θ φ 2 2
      = 8 * Real.pi * interiorSphereStressEnergyUp Rc Ra t r θ φ 2 2 := by
  rw [interiorSphereEinsteinUp_diag, interiorSphereMetricInv_thth,
    interiorSphereEinstein_thth Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereStressEnergyUp_thth, interiorSpherePressure]
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin]

/-- `G^{φφ} = 8πp/(r² sin²θ)`: the second raised angular component. -/
lemma interiorSphereEinsteinUp_phph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    interiorSphereEinsteinUp Rc Ra t r θ φ 3 3
      = 8 * Real.pi * interiorSphereStressEnergyUp Rc Ra t r θ φ 3 3 := by
  rw [interiorSphereEinsteinUp_diag, interiorSphereMetricInv_phph,
    interiorSphereEinstein_phph Rc Ra t r θ φ hRc hr h hA hsin,
    interiorSphereStressEnergyUp_phph, interiorSpherePressure]
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin]

/-- The field equations with both indices raised: `G^{ij} = 8π T^{ij}`, at all
sixteen index pairs. -/
lemma interiorSphereEinsteinUp_eq (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < interiorSphereLapse Rc r) (hA : interiorSphereLapseCoefficient Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (i j : Fin 4) :
    interiorSphereEinsteinUp Rc Ra t r θ φ i j
      = 8 * Real.pi * interiorSphereStressEnergyUp Rc Ra t r θ φ i j := by
  fin_cases i <;> fin_cases j
  · exact interiorSphereEinsteinUp_tt Rc Ra t r θ φ hRc hr h hA hsin
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · exact interiorSphereEinsteinUp_rr Rc Ra t r θ φ hRc hr h hA hsin
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · exact interiorSphereEinsteinUp_thth Rc Ra t r θ φ hRc hr h hA hsin
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [interiorSphereEinsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      interiorSphereStressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · exact interiorSphereEinsteinUp_phph Rc Ra t r θ φ hRc hr h hA hsin

/-! ## F. The contracted Bianchi identity -/

/-- The raised Einstein tensor as a field on the coordinate chart. -/
noncomputable def interiorSphereEinsteinUpChart (Rc Ra : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  interiorSphereEinsteinUp Rc Ra (x 0) (x 1) (x 2) (x 3) i j

/-- Near a regular point the raised Einstein tensor is `8π` times the raised
stress-energy tensor. This is the pointwise field equation read as an identity of
fields, which is what the divergence needs. -/
lemma interiorSphereEinsteinUpChart_eventuallyEq (Rc Ra : ℝ) (x : Fin 4 → ℝ)
    (hRc : Rc ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (h : 0 < interiorSphereLapse Rc (x 1))
    (hA : interiorSphereLapseCoefficient Rc Ra (x 1) ≠ 0) (i j : Fin 4) :
    (fun y : Fin 4 → ℝ => interiorSphereEinsteinUpChart Rc Ra y i j)
      =ᶠ[nhds x] fun y => 8 * Real.pi * interiorSphereStressEnergyUpChart Rc Ra y i j := by
  have hy1 : ∀ᶠ y : Fin 4 → ℝ in nhds x, y 1 ≠ 0 :=
    (isOpen_ne.preimage (continuous_apply 1)).mem_nhds hr
  have hysin : ∀ᶠ y : Fin 4 → ℝ in nhds x, Real.sin (y 2) ≠ 0 :=
    (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 2))).mem_nhds hsin
  have hAcont : Continuous fun s : ℝ => interiorSphereLapseCoefficient Rc Ra s := by
    unfold interiorSphereLapseCoefficient
    fun_prop
  have hyA : ∀ᶠ y : Fin 4 → ℝ in nhds x,
      interiorSphereLapseCoefficient Rc Ra (y 1) ≠ 0 :=
    (isOpen_ne.preimage (hAcont.comp (continuous_apply 1))).mem_nhds hA
  have hlapseCont : Continuous fun s : ℝ => interiorSphereLapse Rc s := by
    unfold interiorSphereLapse
    fun_prop
  have hypos : ∀ᶠ y : Fin 4 → ℝ in nhds x, 0 < interiorSphereLapse Rc (y 1) :=
    (isOpen_lt continuous_const (hlapseCont.comp (continuous_apply 1))).mem_nhds h
  filter_upwards [hy1, hysin, hyA, hypos] with y h1 h2 h3 h4
  simp only [interiorSphereEinsteinUpChart]
  exact interiorSphereEinsteinUp_eq Rc Ra (y 0) (y 1) (y 2) (y 3) hRc h1 h4 h3 h2 i j

/-- The contracted Bianchi identity for the interior, `∇_μ G^{μν} = 0`. The
Einstein tensor equals `8π` times the stress-energy tensor near the point, and
that divergence vanishes, so this one does too. -/
lemma interiorSphereBianchi (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4)
    (hRc : Rc ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (h : 0 < interiorSphereLapse Rc (x 1))
    (hA : interiorSphereLapseCoefficient Rc Ra (x 1) ≠ 0) :
    chartDivergence (fun i j k => interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) i j k)
      (fun y i j => interiorSphereEinsteinUpChart Rc Ra y i j) x ν = 0 := by
  have hx : ∀ i j, interiorSphereEinsteinUpChart Rc Ra x i j
      = 8 * Real.pi * interiorSphereStressEnergyUpChart Rc Ra x i j := fun i j =>
    interiorSphereEinsteinUp_eq Rc Ra (x 0) (x 1) (x 2) (x 3) hRc hr h hA hsin i j
  have hd : ∀ μ : Fin 4, CoordinateCurvature.coordDeriv μ
      (fun y => interiorSphereEinsteinUpChart Rc Ra y μ ν) x
      = 8 * Real.pi * CoordinateCurvature.coordDeriv μ
        (fun y => interiorSphereStressEnergyUpChart Rc Ra y μ ν) x := by
    intro μ
    rw [CoordinateCurvature.coordDeriv_congr_nhds μ x
      (interiorSphereEinsteinUpChart_eventuallyEq Rc Ra x hRc hr hsin h hA μ ν),
      CoordinateCurvature.coordDeriv_const_mul]
  have h1 : (∑ μ : Fin 4, CoordinateCurvature.coordDeriv μ
        (fun y => interiorSphereEinsteinUpChart Rc Ra y μ ν) x)
      = 8 * Real.pi * ∑ μ : Fin 4, CoordinateCurvature.coordDeriv μ
        (fun y => interiorSphereStressEnergyUpChart Rc Ra y μ ν) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => hd μ
  have h2 : (∑ μ : Fin 4, ∑ k : Fin 4,
        interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ k
          * interiorSphereEinsteinUpChart Rc Ra x k ν)
      = 8 * Real.pi * ∑ μ : Fin 4, ∑ k : Fin 4,
        interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ k
          * interiorSphereStressEnergyUpChart Rc Ra x k ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx k ν]
    ring
  have h3 : (∑ μ : Fin 4, ∑ k : Fin 4,
        interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ k
          * interiorSphereEinsteinUpChart Rc Ra x μ k)
      = 8 * Real.pi * ∑ μ : Fin 4, ∑ k : Fin 4,
        interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ k
          * interiorSphereStressEnergyUpChart Rc Ra x μ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx μ k]
    ring
  have hgoal : chartDivergence
      (fun i j k => interiorSphereChristoffel Rc Ra (x 0) (x 1) (x 2) (x 3) i j k)
      (fun y i j => interiorSphereEinsteinUpChart Rc Ra y i j) x ν
      = 8 * Real.pi * interiorSphereDivergence Rc Ra x ν := by
    rw [chartDivergence, h1, h2, h3, interiorSphereDivergence, chartDivergence]
    ring
  rw [hgoal, interiorSphereDivergence_eq_zero Rc Ra x ν hRc hr hsin h hA, mul_zero]

end GeneralRelativity.InitialData
