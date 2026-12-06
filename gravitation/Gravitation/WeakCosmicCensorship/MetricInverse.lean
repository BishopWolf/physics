/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime
public import Gravitation.WeakCosmicCensorship.ChartCalculus
public import Gravitation.WeakCosmicCensorship.MetricCompatibility
public import PhyslibAlpha.Mathematics.Calculus.MatrixDeriv

/-!
# The derivative of the inverse slice metric

The inverse of the slice metric is differentiable where the determinant is nonzero, and its chart
derivative is minus the inverse metric contracted against the derivative of the metric.

## i. Overview

Every contraction through `ginv3` that is differentiated -- the trace of a symmetric tensor being the
case the momentum constraint needs -- differentiates the inverse metric.  The inverse of a matrix is
`det⁻¹ • adjugate`, so its components are differentiable wherever the determinant does not vanish;
the determinant is continuous, so it stays nonzero near a point where it is nonzero.  With the
inverse differentiable, the identity `g⁻¹ g = 1` can be differentiated and solved for the derivative
of the inverse, which is the classical formula `∂ g⁻¹ = - g⁻¹ (∂ g) g⁻¹`.

## ii. Key results

- `eventually_det_ne_zero` --- the determinant is nonzero near a point where it is nonzero
- `eventually_ginv3_mul` --- the inverse metric contracts with the metric to the identity, near a point
- `ginv3_differentiableAt` --- a component of the inverse metric is differentiable
- `pd3_ginv3` --- the chart derivative of the inverse metric
- `pd3_ginv3_christoffel` --- metric compatibility of the inverse metric

## iii. Table of contents

- `A. Nonvanishing of the determinant near a point`
- `B. Differentiability of the inverse metric`
- `C. The derivative of the inverse metric`
- `D. Metric compatibility of the inverse metric`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* J. R. Magnus and H. Neudecker, *Matrix Differential Calculus with Applications in Statistics and Econometrics* (3rd ed., 2019), Ch. 8. [ref: magnus_neudecker_2019]
-/

@[expose] public section

open Set Filter
open scoped Matrix Topology
namespace WeakCosmicCensorship

/-! ## A. Nonvanishing of the determinant near a point -/

/-- The determinant of the metric stays nonzero near a point where it is nonzero. -/
lemma eventually_det_ne_zero (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (h y).det ≠ 0 := by
  have hdetd : DifferentiableAt ℝ (fun y : Coords3 => (h y).det) x :=
    DifferentiableAt.matrix_det (M := h) hgD
  exact hdetd.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hdet)

/-- Near a point of nonvanishing determinant the inverse metric contracts with the metric to the
identity. -/
lemma eventually_ginv3_mul (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (i j : Fin 3) :
    ∀ᶠ y in 𝓝 x, ∑ k : Fin 3, ginv3 h y i k * h y k j = if i = j then 1 else 0 := by
  filter_upwards [eventually_det_ne_zero h hgD hdet] with y hy
  have hy' : IsUnit (h y).det := isUnit_iff_ne_zero.mpr hy
  have h' := Matrix.nonsing_inv_mul (h y) hy'
  have hij := congrFun (congrFun h' i) j
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hij

/-! ## B. Differentiability of the inverse metric -/

/-- A component of the inverse metric is differentiable where the metric is entrywise
differentiable and its determinant is nonzero. -/
lemma ginv3_differentiableAt (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a b : Fin 3) :
    DifferentiableAt ℝ (fun y => ginv3 h y a b) x := by
  simpa [ginv3] using DifferentiableAt.matrix_inv (M := h) hgD hdet a b

/-! ## C. The derivative of the inverse metric -/

/-- The chart derivative of the inverse metric: differentiating `h⁻¹ h = 1` and solving for the
derivative of `h⁻¹` gives `∂_a (h⁻¹)^{ib} = -∑_{j,k} (h⁻¹)^{ik} (∂_a h_{kj}) (h⁻¹)^{jb}`. -/
lemma pd3_ginv3 (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a i b : Fin 3) :
    pd3 a (fun y => ginv3 h y i b) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
  have hgiD : ∀ i k, DifferentiableAt ℝ (fun y => ginv3 h y i k) x :=
    fun i k => ginv3_differentiableAt h hgD hdet i k
  -- the right inverse at the point
  have hInvR : ∀ k j, ∑ e : Fin 3, h x k e * ginv3 h x e j = if k = j then 1 else 0 := by
    intro k j
    have hx' : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hdet
    have h' := Matrix.mul_nonsing_inv (h x) hx'
    have hkj := congrFun (congrFun h' k) j
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hkj
  -- derivative of a component of the identity `h⁻¹ h = 1` in the row `i`, column `j`
  have hderiv : ∀ j : Fin 3,
      (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
        + ∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x = 0 := by
    intro j
    have hconst : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x = 0 := by
      have hev : (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j)
          =ᶠ[𝓝 x] fun _ => if i = j then 1 else 0 :=
        eventually_ginv3_mul h hgD hdet i j
      rw [pd3, hev.fderiv_eq]
      simp
    have hexp : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
        = (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
          + ∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x := by
      have hsum : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
          = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k * h y k j) x := by
        simp only [pd3]
        rw [fderiv_fun_sum (u := Finset.univ)
          (A := fun k y => ginv3 h y i k * h y k j)
          (fun k _ => (hgiD i k).mul (hgD k j)), sum_apply]
      calc pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
          = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k * h y k j) x := hsum
        _ = ∑ k : Fin 3, (pd3 a (fun y => ginv3 h y i k) x * h x k j
              + ginv3 h x i k * pd3 a (fun y => h y k j) x) :=
            Finset.sum_congr rfl fun k _ => pd3_mul a _ _ x (hgiD i k) (hgD k j)
        _ = _ := Finset.sum_add_distrib
    rw [← hexp, hconst]
  -- contract with the inverse metric: the row `i` of `h⁻¹` appears
  have hmain : (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
        * (∑ j : Fin 3, h x k j * ginv3 h x j b))
      + ∑ k : Fin 3, ginv3 h x i k * (∑ j : Fin 3, pd3 a (fun y => h y k j) x
        * ginv3 h x j b) = 0 := by
    have hzero : (∑ j : Fin 3, (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
          * ginv3 h x j b)
        + ∑ j : Fin 3, (∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x)
          * ginv3 h x j b = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← add_mul, hderiv j, zero_mul]
    have h1 : ∑ j : Fin 3, (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
        * ginv3 h x j b
        = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
          * (∑ j : Fin 3, h x k j * ginv3 h x j b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 : ∑ j : Fin 3, (∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x)
        * ginv3 h x j b
        = ∑ k : Fin 3, ginv3 h x i k
          * (∑ j : Fin 3, pd3 a (fun y => h y k j) x * ginv3 h x j b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← h1, ← h2]
    exact hzero
  -- the coefficient of `∂ h⁻¹` is `δ`, and the goal sum is the second term
  have hcoef : ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
      * (∑ j : Fin 3, h x k j * ginv3 h x j b) = pd3 a (fun y => ginv3 h y i b) x := by
    simp only [hInvR]
    simp
  rw [hcoef] at hmain
  have hgoal : ∑ k : Fin 3, ginv3 h x i k
      * (∑ j : Fin 3, pd3 a (fun y => h y k j) x * ginv3 h x j b)
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hgoal] at hmain
  linarith [hmain]

/-! ## D. Metric compatibility of the inverse metric

Contracting `∂ h⁻¹ = - h⁻¹ (∂ h) h⁻¹` with the metric compatibility of `h` and using that the metric
and its inverse contract to the identity turns the derivative of the inverse metric into two
Christoffel symbols.  This is `∇ g⁻¹ = 0` in components, and it is what cancels the Christoffel terms
of the covariant derivative when the trace of a tensor is differentiated.
-/


/-- Metric compatibility of the inverse slice metric. -/
lemma pd3_ginv3_christoffel (h : Field3) {x : Coords3}
    (hh : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a c b : Fin 3) :
    pd3 b (fun y => ginv3 h y a c) x
      = -(∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x)
        - ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
  -- the right inverse, needed to contract the metric with the inverse metric
  have hInvR : ∀ e c : Fin 3, ∑ j : Fin 3, h x e j * ginv3 h x j c = if e = c then 1 else 0 := by
    intro e c
    have hx' : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hdet
    have h' := Matrix.mul_nonsing_inv (h x) hx'
    have := congrFun (congrFun h' e) c
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using this
  have hInvL : ∀ c k : Fin 3, ∑ a : Fin 3, ginv3 h x a k * h x a c = if k = c then 1 else 0 := by
    intro c k
    have hsymx : ∀ a b : Fin 3, h x a b = h x b a := hsym x
    have h' := sum_ginv3_mul_metric' (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet) hsymx k c
    simpa using h'
  have hInvL' : ∀ a e : Fin 3, ∑ k : Fin 3, ginv3 h x a k * h x k e = if a = e then 1 else 0 := by
    intro a e
    have hsymg : ∀ d a : Fin 3, ginv3 h x d a = ginv3 h x a d :=
      fun d a => ginv3_symm (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet) (hsym x) d a
    rw [← hInvL e a]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hsymg d a]
  have hderiv : pd3 b (fun y => ginv3 h y a c) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c :=
    pd3_ginv3 h hh hdet b a c
  have hcompat : ∀ k j : Fin 3, pd3 b (fun y => h y k j) x
      = (∑ e : Fin 3, christoffel3 h e b k x * h x e j)
        + ∑ e : Fin 3, christoffel3 h e b j x * h x k e :=
    fun k j => pd3_metric_eq_christoffel3 (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet)
      hsym b k j
  rw [hderiv]
  -- expand the metric derivative and split the two Christoffel sums
  have hexp : ∑ j : Fin 3, ∑ k : Fin 3,
        ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c
      = (∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x)
        + ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
    have h1 : ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
        = ∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x := by
      have : ∀ k : Fin 3, ∑ j : Fin 3,
            ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
          = ginv3 h x a k * christoffel3 h c b k x := by
        intro k
        calc ∑ j : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
            = ∑ j : Fin 3, ∑ e : Fin 3,
                ginv3 h x a k * christoffel3 h e b k x * (h x e j * ginv3 h x j c) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
          _ = ∑ e : Fin 3, ginv3 h x a k * christoffel3 h e b k x
                * (∑ j : Fin 3, h x e j * ginv3 h x j c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.mul_sum]
          _ = ginv3 h x a k * christoffel3 h c b k x := by
                simp only [hInvR]
                simp
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => this k
    -- the second sum
    have h2 : ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
        = ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
      have : ∀ j : Fin 3, ∑ k : Fin 3,
            ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
          = christoffel3 h a b j x * ginv3 h x j c := by
        intro j
        calc ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
            = ∑ k : Fin 3, ∑ e : Fin 3,
                ginv3 h x a k * h x k e * (christoffel3 h e b j x * ginv3 h x j c) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
          _ = ∑ e : Fin 3, (∑ k : Fin 3, ginv3 h x a k * h x k e)
                * (christoffel3 h e b j x * ginv3 h x j c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.sum_mul]
          _ = christoffel3 h a b j x * ginv3 h x j c := by
                simp only [hInvL']
                simp
      exact Finset.sum_congr rfl fun j _ => this j
    calc ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c
        = ∑ j : Fin 3, ∑ k : Fin 3,
            ginv3 h x a k * ((∑ e : Fin 3, christoffel3 h e b k x * h x e j)
              + ∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hcompat k j]
      _ = (∑ j : Fin 3, ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c)
            + ∑ j : Fin 3, ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_add, add_mul]
      _ = _ := by rw [h1, h2]
  rw [hexp]
  ring


end WeakCosmicCensorship
