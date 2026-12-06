/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil

The Gauss-Weingarten equations of a hypersurface, in the chart calculus of the development.

## i. Overview

The Gauss identity for a slice is the statement that the ambient Riemann tensor pulled back along
the frame is the intrinsic curvature plus the quadratic term of the second fundamental form.  Its
proof differentiates the Gauss formula `connD = Γ³ J + K n` once more, and for that it needs the
derivative of the unit normal: the Weingarten equation

  `∇_c n = - K_c{}^a J_a`.

That equation is what the two orthogonality relations give when they are differentiated.  This
module carries the first step, the derivative of the normalisation `g(n, n) = -1` and of the
orthogonality `g(n, J_b) = 0` along the slice, in the expanded form the Weingarten derivation
consumes, together with the metric-compatibility identity that turns those derivatives into
`⟨∇n, J_b⟩ + ⟨n, ∇J_b⟩`.
-/

module

public import Gravitation.WeakCosmicCensorship.PullbackCurvature

/-!
## ii. Key results

- `pd3_gip_expand` -- the derivative of `gip` along the slice, expanded into the derivative of the
  metric composed with the immersion and the derivatives of the two vectors
- `pd3_gip_normal_eq_zero` -- that derivative vanishes for a unit timelike normal
- `pd3_gip_jac_expand` -- the same expansion for `g(n, J_b)`
- `pd3_gip_jac_eq_zero` -- it vanishes when the normal is orthogonal to the frame
- `pd3_metric_gip_split` -- metric compatibility in the slice frame: the contracted derivative of
  the metric splits into the two Christoffel contractions, one per slot

## iii. Table of contents

- `A. Declarations`
-/

@[expose] public section

open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix

namespace WeakCosmicCensorship

variable {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {n : Coords3 → Coords}
  {x : Coords3}

/-- The chart derivative of `gip g (ι ·) u v` along the slice, expanded: the derivative of the
metric composed with the immersion, plus the derivative of each vector. -/
lemma pd3_gip_expand (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x) (c : Fin 3) :
    pd3 c (fun y => gip g (ι y) (n y) (n y)) x
      = (∑ A : Fin 4, ∑ B : Fin 4,
          pd3 c (fun y => g (ι y) A B) x * n x A * n x B)
        + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
            (pd3 c (fun y => n y A) x * n x B + n x A * pd3 c (fun y => n y B) x) := by
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hcomp : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hιd
  have hdir : ∀ A : Fin 4, DifferentiableAt ℝ (fun y => n y A) x := fun A =>
    (differentiableAt_apply (𝕜 := ℝ) (i := A) (f := n x)).comp x hn
  have hfun : (fun y => gip g (ι y) (n y) (n y))
      = fun y => ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * n y B := by
    funext y
    rfl
  rw [hfun]
  have hinner : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * n y A * n y B) x := by
    intro A
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * n y A * n y B)
      (fun B _ => ((hcomp A B).mul (hdir A)).mul (hdir B))
    have heq : (fun y => ∑ B : Fin 4, g (ι y) A B * n y A * n y B)
        = ∑ B : Fin 4, fun y => g (ι y) A B * n y A * n y B := by
      funext y
      simp
    rw [heq]
    exact h
  rw [pd3_sum_finset (a := c)
    (F := fun A y => ∑ B : Fin 4, g (ι y) A B * n y A * n y B) (x := x)
    (hF := fun A _ => hinner A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := c)
    (F := fun B y => g (ι y) A B * n y A * n y B) (x := x)
    (hF := fun B _ => ((hcomp A B).mul (hdir A)).mul (hdir B))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * n y A) (g := fun y => n y B)
    (hf := (hcomp A B).mul (hdir A)) (hg := hdir B)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => n y A)
    (hf := hcomp A B) (hg := hdir A)]
  ring

/-- The chart derivative of `g(n, J_b)` along the slice, expanded: the derivative of the metric
composed with the immersion, the derivative of the normal, and the derivative of the frame. -/
lemma pd3_gip_jac_expand (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x) (b c : Fin 3) :
    pd3 c (fun y => ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b) x
      = (∑ A : Fin 4, ∑ B : Fin 4,
          pd3 c (fun y => g (ι y) A B) x * n x A * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
            (pd3 c (fun y => n y A) x * jac34 ι x B b
              + n x A * pd3 c (fun y => jac34 ι y B b) x) := by
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hcomp : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hιd
  have hdir : ∀ A : Fin 4, DifferentiableAt ℝ (fun y => n y A) x := fun A =>
    (differentiableAt_apply (𝕜 := ℝ) (i := A) (f := n x)).comp x hn
  have hjac : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => jac34 ι y B b) x := fun B =>
    jac34_differentiableAt hι B b
  have hinner : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b) x := by
    intro A
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * n y A * jac34 ι y B b)
      (fun B _ => ((hcomp A B).mul (hdir A)).mul (hjac B))
    have heq : (fun y => ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b)
        = ∑ B : Fin 4, fun y => g (ι y) A B * n y A * jac34 ι y B b := by
      funext y
      simp
    rw [heq]
    exact h
  rw [pd3_sum_finset (a := c)
    (F := fun A y => ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b) (x := x)
    (hF := fun A _ => hinner A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := c)
    (F := fun B y => g (ι y) A B * n y A * jac34 ι y B b) (x := x)
    (hF := fun B _ => ((hcomp A B).mul (hdir A)).mul (hjac B))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * n y A) (g := fun y => jac34 ι y B b)
    (hf := (hcomp A B).mul (hdir A)) (hg := hjac B)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => n y A)
    (hf := hcomp A B) (hg := hdir A)]
  ring

/-- The same derivative, when the normal is orthogonal to the frame: the derivative of
`g(n, J_b) = 0` vanishes. -/
lemma pd3_gip_jac_eq_zero (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b = 0) (b c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4,
        pd3 c (fun y => g (ι y) A B) x * n x A * jac34 ι x B b)
      + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (pd3 c (fun y => n y A) x * jac34 ι x B b
            + n x A * pd3 c (fun y => jac34 ι y B b) x) = 0 := by
  rw [← pd3_gip_jac_expand hs hx hι hn b c]
  refine (pd3_congr (x := x) ?_).trans (pd3_const c 0 x)
  filter_upwards [hnorm] with y hy
  exact hy b

/-- The same derivative, when the vector field is a unit timelike normal: the derivative of
`g(n, n) = -1` vanishes. -/
lemma pd3_gip_normal_eq_zero (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (hnorm : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4,
        pd3 c (fun y => g (ι y) A B) x * n x A * n x B)
      + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (pd3 c (fun y => n y A) x * n x B + n x A * pd3 c (fun y => n y B) x) = 0 := by
  rw [← pd3_gip_expand hs hx hι hn c, pd3_congr (x := x) hnorm]
  exact pd3_const c (-1) x

/-- Metric compatibility in the slice frame: contracting the derivative of the metric composed with
the immersion with two vectors splits into the two Christoffel contractions, one for each slot.

With `u = n` and `v = J_b` the two sums are exactly the Christoffel parts of `⟨∇_c n, J_b⟩` and
`⟨n, ∇_c J_b⟩`, which is what turns the derivative of `g(n, J_b) = 0` into the Weingarten equation. -/
lemma pd3_metric_gip_split (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (u v : Fin 4 → ℝ) (c : Fin 3) :
    (∑ a : Fin 4, ∑ b : Fin 4, pd3 c (fun y => g (ι y) a b) x * u a * v b)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          (christoffel g F E a (ι x) * g (ι x) F b
            + christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c * u a * v b := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pd3_metric_eq_christoffel_spacetime hs ι x hx hιd a b c]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]

end WeakCosmicCensorship

end
