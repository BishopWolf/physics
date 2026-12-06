/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.FlatSlice

/-!
# The Gauss equation for an affine slice of flat spacetime

For a constant metric and a linear embedding every term of the Gauss equation vanishes, so the identity holds identically.

## i. Overview

With a linear embedding the Jacobian is constant, the Christoffel symbols of the constant ambient metric vanish, the second fundamental form vanishes, and the induced metric is constant, so both sides of the Gauss equation are zero.

## ii. Key results

- `pd3_const'`
- `christoffel3_eq_zero_of_const`
- `riemann3_eq_zero_of_const`
- `jac34_linear`
- `inducedMetric_linear_eq`
- `secondFundForm_linear_zero`
- `gauss_curvature_flat_linear`

## iii. Table of contents

- `A. The Gauss equation for a linear slice of flat spacetime`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. The Gauss equation for a linear slice of flat spacetime

For a constant metric and a linear embedding, the Jacobian is constant, the Christoffel symbols
vanish, so the second fundamental form vanishes, and the induced metric is constant, so the
three-dimensional curvature vanishes. Both sides of the Gauss equation are zero. -/

lemma pd3_const' (a : Fin 3) (c : ℝ) (x : Coords3) : pd3 a (fun _ => c) x = 0 := by
  simp [pd3]

lemma christoffel3_eq_zero_of_const (H : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3) (x : Coords3) :
    christoffel3 (fun _ => H) a b c x = 0 := by
  simp [christoffel3, pd3_const']

lemma riemann3_eq_zero_of_const (H : Matrix (Fin 3) (Fin 3) ℝ) (a b c d : Fin 3) (x : Coords3) :
    riemann3 (fun _ => H) a b c d x = 0 := by
  have h1 : (fun y => christoffel3 (fun _ => H) a d b y) = fun _ => 0 :=
    funext fun y => christoffel3_eq_zero_of_const H a d b y
  have h2 : (fun y => christoffel3 (fun _ => H) a c b y) = fun _ => 0 :=
    funext fun y => christoffel3_eq_zero_of_const H a c b y
  simp [riemann3, h1, h2, pd3_const', christoffel3_eq_zero_of_const]

variable (G : Matrix (Fin 4) (Fin 4) ℝ) (M : Coords3 →L[ℝ] Coords)

lemma jac34_linear (x : Coords3) (A : Fin 4) (a : Fin 3) :
    jac34 (⇑M) x A a = M (dir3 a) A := by
  simp only [jac34, pd3, dir3, Matrix.of_apply]
  have h : HasFDerivAt (fun y : Coords3 => M y A) ((ContinuousLinearMap.proj A).comp M) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.proj A)).comp x
        (ContinuousLinearMap.hasFDerivAt M)
  rw [h.fderiv]
  simp [ContinuousLinearMap.proj_apply]

lemma inducedMetric_linear_eq (x : Coords3) (a b : Fin 3) :
    inducedMetric (fun _ => G) (⇑M) x a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * M (dir3 a) A * M (dir3 b) B := by
  simp [inducedMetric, jac34_linear]

lemma secondFundForm_linear_zero (n : Coords3 → Coords) (x : Coords3) (a b : Fin 3) :
    secondFundForm (fun _ => G) (⇑M) n x a b = 0 := by
  simp [secondFundForm, jac34_linear, christoffel_eq_zero_of_const, pd3_const']

/-- The Gauss equation for an affine slice of flat spacetime: every term of the identity is zero.
-/
lemma gauss_curvature_flat_linear (n : Coords3 → Coords) (x : Coords3) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower (fun _ => G) A B C D (M x) * jac34 (⇑M) x A a * jac34 (⇑M) x B b
        * jac34 (⇑M) x C c * jac34 (⇑M) x D d)
      = (∑ e : Fin 3, inducedMetric (fun _ => G) (⇑M) x a e
          * riemann3 (inducedMetric (fun _ => G) (⇑M)) e b c d x)
        + secondFundForm (fun _ => G) (⇑M) n x a c
          * secondFundForm (fun _ => G) (⇑M) n x b d
        - secondFundForm (fun _ => G) (⇑M) n x a d
          * secondFundForm (fun _ => G) (⇑M) n x b c := by
  rw [gauss_ambient_side_eq_zero]
  have hconst : inducedMetric (fun _ => G) (⇑M)
      = fun _ => Matrix.of (fun a b => ∑ A : Fin 4, ∑ B : Fin 4,
          G A B * M (dir3 a) A * M (dir3 b) B) := by
    funext y
    ext a b
    simpa using inducedMetric_linear_eq G M y a b
  rw [hconst]
  simp [secondFundForm_linear_zero, riemann3_eq_zero_of_const]

end WeakCosmicCensorship

end
