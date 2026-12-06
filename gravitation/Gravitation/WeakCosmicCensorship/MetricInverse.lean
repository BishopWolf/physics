/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime
public import Gravitation.WeakCosmicCensorship.ChartCalculus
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

## iii. Table of contents

- `A. Nonvanishing of the determinant near a point`
- `B. Differentiability of the inverse metric`
- `C. The derivative of the inverse metric`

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

end WeakCosmicCensorship
