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
- `pd_mul` — The four-dimensional chart derivative of a product
- `pd3_mul` — The three-dimensional chart derivative of a product

## iii. Table of contents

- `A. Mixed chart derivatives commute in four dimensions`
- `B. The chart derivative of a product`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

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

/-! ## B. The chart derivative of a product

The product rule for the chart derivatives of both charts, stated on the pointwise product of two
scalar fields.

### B.1. Four dimensions

-/ 

/-- The four-dimensional chart derivative of a product of two differentiable fields. -/
lemma pd_mul (a : Fin 4) (f g : Coords → ℝ) (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd a (fun y => f y * g y) x = pd a f x * g x + f x * pd a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords → ℝ) := rfl
  simp only [pd, hEq, fderiv_mul hf hg]
  simp [Pi.mul_apply, smul_eq_mul]
  ring

/-- The three-dimensional chart derivative of a product of two differentiable fields. -/
lemma pd3_mul (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y * g y) x = pd3 a f x * g x + f x * pd3 a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords3 → ℝ) := rfl
  simp only [pd3, hEq, fderiv_mul hf hg]
  simp [Pi.mul_apply, smul_eq_mul]
  ring

end WeakCosmicCensorship

end
