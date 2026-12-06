/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.MetricInverse

/-!
# The derivative of the trace of a two-tensor

The chart derivative of the trace of a two-tensor with respect to the slice metric is the trace of
its covariant derivative.

## i. Overview

The trace `tr3 h k = h^{ac} k_{ac}` differentiates by the product rule: one term carries the
derivative of the inverse metric and one the derivative of the tensor.  The Christoffel terms of
the first are cancelled by those of the covariant derivative in the second, once the two are
contracted with the inverse metric.  The cancellation is a relabelling of the summation indices and
uses no symmetry of `k`; the symmetry of `h` enters only through the derivative of the inverse
metric, `pd3_ginv3_christoffel`.

## ii. Key results

- `pd3_sum` --- the chart derivative of a sum of functions
- `trace_derivative3` --- the chart derivative of the trace is the trace of the covariant derivative

## iii. Table of contents

- `A. The derivative of a sum`
- `B. The derivative of the trace`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. The derivative of a sum -/

/-- The chart derivative of a sum of functions over the three indices. -/
lemma pd3_sum (b : Fin 3) (f : Fin 3 → Coords3 → ℝ) (x : Coords3)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    pd3 b (fun y => ∑ i : Fin 3, f i y) x = ∑ i : Fin 3, pd3 b (f i) x := by
  have hd : HasFDerivAt (fun y => ∑ i : Fin 3, f i y) (∑ i : Fin 3, fderiv ℝ (f i) x) x := by
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hf i).hasFDerivAt
  rw [pd3, hd.fderiv]
  simp [sum_apply, pd3]

/-! ## B. The derivative of the trace -/

/-- The chart derivative of the trace of a two-tensor is the trace of its covariant derivative.
The metric must be symmetric as a field near the point; the tensor need not be symmetric. -/
lemma trace_derivative3 (h k : Field3) (x : Coords3)
    (hh : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => h y a c) x)
    (hk : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => k y a c) x)
    (hdet : (h x).det ≠ 0) (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a)
    (b : Fin 3) :
    pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x := by
  have hgD : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a c) x :=
    fun a c => ginv3_differentiableAt h hh hdet a c
  have hsumD : ∀ a : Fin 3, DifferentiableAt ℝ
      (fun y => ∑ c : Fin 3, ginv3 h y a c * k y a c) x := by
    intro a
    have h := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun c y => ginv3 h y a c * k y a c)
      (A' := fun c => fderiv ℝ (fun y => ginv3 h y a c * k y a c) x)
      fun c _ => ((hgD a c).mul (hk a c)).hasFDerivAt
    exact h.differentiableAt
  -- differentiate the trace term by term
  have hstep : pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3,
          (pd3 b (fun y => ginv3 h y a c) x * k x a c
            + ginv3 h x a c * pd3 b (fun y => k y a c) x) := by
    simp only [tr3]
    rw [pd3_sum b (fun a y => ∑ c : Fin 3, ginv3 h y a c * k y a c) x hsumD]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd3_sum b (fun c y => ginv3 h y a c * k y a c) x
      (fun c => (hgD a c).mul (hk a c))]
    exact Finset.sum_congr rfl fun c _ => pd3_mul b _ _ x (hgD a c) (hk a c)
  -- the derivative of the inverse metric, through the Christoffel symbols
  have hginv : ∀ a c : Fin 3, pd3 b (fun y => ginv3 h y a c) x
      = -(∑ kk : Fin 3, ginv3 h x a kk * christoffel3 h c b kk x)
        - ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c :=
    fun a c => pd3_ginv3_christoffel h hh hdet hsym a c b
  rw [hstep]
  -- the remaining identity is a relabelling of the summation indices
  simp only [hginv, covDeriv3, Fin.sum_univ_three]
  ring

end WeakCosmicCensorship

end
