/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# Metric compatibility of the chart connection

The derivative of the metric equals the symmetrised Christoffel contraction.

## i. Overview

The chart Christoffel symbols are built from the metric and its inverse, so the derivative of the metric can be recovered from them; this is the identity that the expansion of the Riemann tensor in second derivatives of the metric requires.

## ii. Key results

- `ginv3_symm`
- `sum_ginv3_mul_metric`
- `sum_ginv3_mul_metric'`
- `sum_christoffel3_mul_metric` — The metric-dual of the three-dimensional Christoffel symbol is the symbol of the first kind
- `pd3_metric_eq_christoffel3` — Metric compatibility of the three-dimensional chart connection: the derivative of a component of `h` is the Christoffel symbol contracted with `h`
- `sum_christoffel_mul_metric` — The metric-dual of the four-dimensional Christoffel symbol is the symbol of the first kind
- `isUnit_det_of_inverse` — The inverse relation at every point makes the metric invertible there
- `pd_metric_eq_christoffel` — Metric compatibility of the four-dimensional chart connection: the derivative of a component of `g` is the Christoffel symbol contracted with `g`
- `pd_metric_eq_christoffel_nhds` — Metric compatibility as an identity of functions on a neighbourhood
- `christoffel_symm` — The four-dimensional Christoffel symbol is symmetric in its lower two indices

## iii. Table of contents

- `A. Metric compatibility of the chart connection on the slice`
- `B. Metric compatibility of the four-dimensional chart connection`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open scoped Matrix Topology
open Filter Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. Metric compatibility of the chart connection on the slice

The three-dimensional statements, for `h` and `christoffel3`, are what antisymmetry of `riemann3`
in its first pair and the pair-exchange symmetry need; the four-dimensional ones, in section B, are
the same identities for `g` and `christoffel`, and they are what the `∂Γ` expansion of the
four-dimensional Riemann tensor needs.  The proofs are the same, with the invertibility and
symmetry of the metric supplied explicitly instead of by `IsSpacetime`. -/

variable {h : Field3} {x : Coords3}

lemma ginv3_symm (_hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a)
    (d e : Fin 3) : ginv3 h x d e = ginv3 h x e d := by
  have hT : (h x)ᵀ = h x := by
    ext a b
    exact hsym b a
  calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
    _ = ((h x)ᵀ)⁻¹ d e := by rw [hT]
    _ = (((h x)⁻¹)ᵀ) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((h x)⁻¹) e d := rfl
    _ = ginv3 h x e d := rfl

lemma sum_ginv3_mul_metric (hdet : IsUnit (h x).det) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (h x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_ginv3_mul_metric' (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x e d * h x e c = if d = c then 1 else 0 := by
  rw [← sum_ginv3_mul_metric hdet d c]
  exact Finset.sum_congr rfl fun e _ => by rw [ginv3_symm hdet hsym e d]

/-- The metric-dual of the three-dimensional Christoffel symbol is the symbol of the first kind. -/
lemma sum_christoffel3_mul_metric (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (a b c : Fin 3) :
    ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
  have hsum : ∀ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c)
      = if d = c then 1 else 0 := fun d => sum_ginv3_mul_metric' hdet hsym d c
  calc ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = ∑ e : Fin 3, ∑ d : Fin 3, ((1 / 2 : ℝ) * ginv3 h x e d *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x)) * h x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel3, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 3, ∑ d : Fin 3, ginv3 h x e d * h x e c *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c) *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
        simp only [hsum]
        simp

/-- Metric compatibility of the three-dimensional chart connection: the derivative of a component
of `h` is the Christoffel symbol contracted with `h`. -/
lemma pd3_metric_eq_christoffel3 (hdet : IsUnit (h x).det)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c : Fin 3) :
    pd3 a (fun z => h z b c) x
      = ∑ e : Fin 3, christoffel3 h e a b x * h x e c
        + ∑ e : Fin 3, christoffel3 h e a c x * h x b e := by
  have hbc : pd3 a (fun z => h z c b) x = pd3 a (fun z => h z b c) x := by
    congr 1
    funext z
    exact hsym z c b
  have h2 : ∑ e : Fin 3, christoffel3 h e a c x * h x b e
      = ∑ e : Fin 3, christoffel3 h e a c x * h x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x b e]
  rw [sum_christoffel3_mul_metric hdet (fun a b => hsym x a b) a b c, h2,
    sum_christoffel3_mul_metric hdet (fun a b => hsym x a b) a c b, hbc]
  ring

/-! ## B. Metric compatibility of the four-dimensional chart connection

The same three identities for the four-dimensional chart: the inverse relation, the symbol of the
first kind, and metric compatibility.  With the symmetry of `g` assumed as a function of the point
they hold for every `x`, and they are what the expansion of `riemann` in second derivatives of `g`
consumes. -/

variable {g : MetricField} {x : Coords}

lemma ginv_symm (_hdet : IsUnit (g x).det) (hsym : ∀ a b : Fin 4, g x a b = g x b a)
    (d e : Fin 4) : ginv g x d e = ginv g x e d := by
  have hT : (g x)ᵀ = g x := by
    ext a b
    exact hsym b a
  calc ginv g x d e = ((g x)⁻¹) d e := rfl
    _ = ((g x)ᵀ)⁻¹ d e := by rw [hT]
    _ = (((g x)⁻¹)ᵀ) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((g x)⁻¹) e d := rfl
    _ = ginv g x e d := rfl

lemma sum_ginv_mul_metric (hdet : IsUnit (g x).det) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (g x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_ginv_mul_metric' (hdet : IsUnit (g x).det)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x e d * g x e c = if d = c then 1 else 0 := by
  rw [← sum_ginv_mul_metric hdet d c]
  exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm hdet hsym e d]

/-- The metric-dual of the four-dimensional Christoffel symbol is the symbol of the first kind. -/
lemma sum_christoffel_mul_metric (hdet : IsUnit (g x).det)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a) (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := fun d => sum_ginv_mul_metric' hdet hsym d c
  calc ∑ e : Fin 4, christoffel g e a b x * g x e c
      = ∑ e : Fin 4, ∑ d : Fin 4, ((1 / 2 : ℝ) * ginv g x e d *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x)) * g x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ d : Fin 4, ginv g x e d * g x e c *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c) *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
        simp only [hsum]
        simp

/-- The four-dimensional Christoffel symbol is symmetric in its lower two indices whenever the
metric is symmetric as a function of the point. -/
lemma christoffel_symm (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (k i j : Fin 4) :
    christoffel g k i j x = christoffel g k j i x := by
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : pd i (fun z => g z d j) x = pd i (fun z => g z j d) x := by
    congr 1
    funext z
    exact hsym z d j
  have h2 : pd j (fun z => g z i d) x = pd j (fun z => g z d i) x := by
    congr 1
    funext z
    exact hsym z i d
  have h3 : pd d (fun z => g z i j) x = pd d (fun z => g z j i) x := by
    congr 1
    funext z
    exact hsym z i j
  rw [h1, h2, h3]
  ring

/-- Metric compatibility of the four-dimensional chart connection: the derivative of a component
of `g` is the Christoffel symbol contracted with `g`. -/
lemma pd_metric_eq_christoffel (hdet : IsUnit (g x).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    congr 1
    funext z
    exact hsym z c b
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x b e]
  rw [sum_christoffel_mul_metric hdet (fun a b => hsym x a b) a b c, h2,
    sum_christoffel_mul_metric hdet (fun a b => hsym x a b) a c b, hbc]
  ring

/-- The inverse relation at every point makes the metric invertible there.  The hypothesis
`∑_a ginv g y a m * g y a j = δ_mj` says that `(ginv g y)ᵀ * g y = 1`, so `det (ginv g y)` times
`det (g y)` is one and `det (g y)` is nonzero. -/
lemma isUnit_det_of_inverse (g : MetricField)
    (hinv : ∀ y : Coords, ∀ m j : Fin 4,
      ∑ a : Fin 4, ginv g y a m * g y a j = if m = j then 1 else 0) (y : Coords) :
    IsUnit (g y).det := by
  have hmul : Matrix.transpose (ginv g y) * g y = 1 := by
    ext m j
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using hinv y m j
  have hdet : (Matrix.transpose (ginv g y)).det * (g y).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, mul_zero] at hdet
  exact one_ne_zero hdet.symm

/-- Metric compatibility as an identity of functions on a neighbourhood: the derivative of a
component of the metric equals its Christoffel contraction at every point, so the two functions
agree near `x`. -/
lemma pd_metric_eq_christoffel_nhds (g : MetricField) (x : Coords)
    (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (q α σ : Fin 4) :
    (fun y => pd q (fun z => g z α σ) y) =ᶠ[𝓝 x]
      fun y => (∑ β, christoffel g β q α y * g y β σ) + ∑ β, christoffel g β q σ y * g y α β :=
  Eventually.of_forall fun y => pd_metric_eq_christoffel (g := g) (x := y) (hdet y) hsym q α σ

end WeakCosmicCensorship

end
