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
- `pd3_pd3_comm` — The same for a `C^2` field on the slice
- `pd_congr_nhds` — The chart derivative depends only on a neighbourhood of the point
- `pd_add` — The chart derivative of a sum
- `pd_sub` — The chart derivative of a difference
- `pd_sum` — The chart derivative of a finite sum
- `pd_mul` — The four-dimensional chart derivative of a product
- `pd3_mul` — The three-dimensional chart derivative of a product
- `pd_comp` — The four-dimensional chart chain rule
- `jac_comp` — The Jacobian of a composition is the product of the Jacobians
- `pd3_comp` — The chart derivative of an ambient function composed with the embedding, as the ambient gradient contracted with the Jacobian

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

/-- Mixed chart partial derivatives of a `C^2` scalar field on the slice commute. -/
lemma pd3_pd3_comm (a b : Fin 3) (f : Coords3 → ℝ) (x : Coords3)
    (hf : ContDiffAt ℝ 2 f x) :
    pd3 a (fun y => pd3 b f y) x = pd3 b (fun y => pd3 a f y) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 a) x)
  simp only [pd3, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir3 a) (dir3 b)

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

/-- The four-dimensional chain rule for the chart derivative. -/
lemma pd_comp (a : Fin 4) (φ : Coords → ℝ) (F : Coords → Coords) (x : Coords)
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pd a (fun y => φ (F y)) x = ∑ A : Fin 4, pd A φ (F x) * jac F x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (F y)) = φ ∘ F := rfl
  have hderiv : HasFDerivAt (φ ∘ F) ((fderiv ℝ φ (F x)).comp (fderiv ℝ F x)) x :=
    hφ.hasFDerivAt.comp x hF.hasFDerivAt
  have h1 : pd a (fun y => φ (F y)) x
      = fderiv ℝ φ (F x) (fderiv ℝ F x (dir a)) := by
    rw [hfun]
    simp only [pd, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (F x) v = ∑ A : Fin 4, v A * pd A φ (F x) := by
    intro v
    show (fderiv ℝ φ (F x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (F x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ F x (dir a)) A = jac F x A a from by
    simp [jac, pd, fderiv_apply hF A]]
  ring

/-- The Jacobian of a composition is the product of the Jacobians. -/
lemma jac_comp (F G : Coords → Coords) (x : Coords)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jac (F ∘ G) x = jac F (G x) * jac G x := by
  ext a b
  simp only [jac, Matrix.of_apply, Matrix.mul_apply, Function.comp_apply]
  have hFcoord : DifferentiableAt ℝ (fun y => F y a) (G x) :=
    (differentiableAt_apply (𝕜 := ℝ) (i := a) (f := F (G x))).comp (G x) hF
  rw [pd_comp b (fun y => F y a) G x hFcoord hG]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [jac]

/-- The chart derivative of a function of the ambient point composed with the embedding
is the ambient gradient contracted with the Jacobian of the embedding. -/
lemma pd3_comp (a : Fin 3) (φ : Coords → ℝ) (ι : Coords3 → Coords) (x : Coords3)
    (hφ : DifferentiableAt ℝ φ (ι x)) (hι : DifferentiableAt ℝ ι x) :
    pd3 a (fun y => φ (ι y)) x = ∑ A : Fin 4, pd A φ (ι x) * jac34 ι x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (ι y)) = φ ∘ ι := rfl
  have hderiv : HasFDerivAt (φ ∘ ι) ((fderiv ℝ φ (ι x)).comp (fderiv ℝ ι x)) x :=
    hφ.hasFDerivAt.comp x hι.hasFDerivAt
  have h1 : pd3 a (fun y => φ (ι y)) x
      = fderiv ℝ φ (ι x) (fderiv ℝ ι x (dir3 a)) := by
    rw [hfun]
    simp only [pd3, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (ι x) v = ∑ A : Fin 4, v A * pd A φ (ι x) := by
    intro v
    show (fderiv ℝ φ (ι x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (ι x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ ι x (dir3 a)) A = jac34 ι x A a from by
    simp [jac34, pd3, fderiv_apply hι A]]
  ring


end WeakCosmicCensorship

end
