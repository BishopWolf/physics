/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# Mixed chart derivatives commute

The chart partial derivatives of a `C^2` scalar field commute, and a product of differentiable fields obeys the product rule.

## i. Overview

Every curvature identity below differentiates Christoffel symbols, so it needs the symmetry of second derivatives in the chart.  This module supplies it from the symmetry of the second Fréchet derivative.  It also supplies the product rule, which is what lets a derivative be pushed through the contractions of the metric with a tensor.

## ii. Key results

- `pd_pd_comm` — Mixed chart partial derivatives of a `C^2` scalar field commute
- `pd_congr_nhds` — The chart derivative depends only on a neighbourhood of the point
- `pd_add` — The chart derivative of a sum
- `pd_sub` — The chart derivative of a difference
- `pd_sum` — The chart derivative of a finite sum
- `pd_mul` — The four-dimensional chart derivative of a product
- `pd3_mul` — The three-dimensional chart derivative of a product

## iii. Table of contents

- `A. Mixed chart derivatives commute in four dimensions`
- `B. The chart derivative of sums and products`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set Filter Topology
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. Mixed chart derivatives commute in four dimensions

The four-dimensional analogue of `pd3_pd3_comm`, needed for the `∂Γ` expansion of the Riemann
tensor: the chart partial derivatives of a `C^2` scalar field commute. -/

/-- Mixed chart partial derivatives of a `C^2` scalar field commute. -/
lemma pd_pd_comm (a b : Fin 4) (f : Coords → ℝ) (x : Coords)
    (hf : ContDiffAt ℝ 2 f x) :
    pd a (fun y => pd b f y) x = pd b (fun y => pd a f y) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir a) x)
  simp only [pd, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir a) (dir b)

/-! ## B. The chart derivative of sums and products

The linearity and product rules for the chart derivatives of both charts, stated on the pointwise
sum and product of scalar fields, together with the germ congruence that lets a derivative be
computed from an identity that holds only near the point.

### B.1. Four dimensions

-/

/-- The chart derivative depends only on the values of the field on a neighbourhood of the point. -/
lemma pd_congr_nhds (a : Fin 4) (f g : Coords → ℝ) (x : Coords) (hfg : f =ᶠ[𝓝 x] g) :
    pd a f x = pd a g x := by
  simp only [pd]
  rw [hfg.fderiv_eq]

/-- The four-dimensional chart derivative of a sum of two differentiable fields. -/
lemma pd_add (a : Fin 4) (f g : Coords → ℝ) (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd a (fun y => f y + g y) x = pd a f x + pd a g x := by
  have hEq : (fun y => f y + g y) = (f + g : Coords → ℝ) := rfl
  simp only [pd, hEq, fderiv_add hf hg]
  simp

/-- The four-dimensional chart derivative of a difference of two differentiable fields. -/
lemma pd_sub (a : Fin 4) (f g : Coords → ℝ) (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd a (fun y => f y - g y) x = pd a f x - pd a g x := by
  have hEq : (fun y => f y - g y) = (f - g : Coords → ℝ) := rfl
  simp only [pd, hEq, fderiv_sub hf hg]
  simp

/-- The four-dimensional chart derivative of a finite sum of differentiable fields. -/
lemma pd_sum {ι : Type*} [Fintype ι] (a : Fin 4) (f : ι → Coords → ℝ) (x : Coords)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    pd a (fun y => ∑ i, f i y) x = ∑ i, pd a (f i) x := by
  have h := HasFDerivAt.sum (u := Finset.univ) fun i _ => (hf i).hasFDerivAt
  have hEq : (fun y => ∑ i, f i y) = (∑ i, f i) := by funext y; simp
  simp only [pd, hEq, h.fderiv]
  simp

/-- The four-dimensional chart derivative of a product of two differentiable fields. -/
lemma pd_mul (a : Fin 4) (f g : Coords → ℝ) (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd a (fun y => f y * g y) x = pd a f x * g x + f x * pd a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords → ℝ) := rfl
  simp only [pd, hEq, fderiv_mul hf hg]
  simp [smul_eq_mul]
  ring

/-- The three-dimensional chart derivative of a product of two differentiable fields. -/
lemma pd3_mul (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y * g y) x = pd3 a f x * g x + f x * pd3 a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords3 → ℝ) := rfl
  simp only [pd3, hEq, fderiv_mul hf hg]
  simp [smul_eq_mul]
  ring

end WeakCosmicCensorship

end
