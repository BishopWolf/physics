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

  `∇_c n = K_c{}^a J_a`.

The sign is plus because `secondFundForm` is minus the normal projection of the covariant
derivative of the frame, `K_cb = -⟨∇_c J_b, n⟩`, so differentiating `⟨n, J_b⟩ = 0` gives
`⟨∇_c n, J_b⟩ = K_cb`.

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
- `connDN` -- the covariant derivative of the normal along the slice
- `sum4_outer_inner`, `sum4_second_fourth` -- rotations of a fourfold sum over `Fin 4`, used to
  match the index order the frame decomposition wants
- `gip_connDN_jac` -- the tangential components of `connDN` are the second fundamental form,
  `⟨∇_c n, J_b⟩ = K_cb`
- `gip_connDN_normal` -- its normal component vanishes, `⟨∇_c n, n⟩ = 0`
- `connDN_eq_secondFundForm` -- the Weingarten equation in vector form,
  `∇_c n = Σ_a (h⁻¹ K_c·)_a J_a`, from the frame decomposition and the two pairings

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

/-- Reindexing a fourfold sum over `Fin 4`: exchanging the outermost and the innermost position. -/
lemma sum4_outer_inner (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := by
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        exact Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ c, ∑ a, f a b c d := by
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := Finset.sum_comm

/-- Reindexing a fourfold sum over `Fin 4`: exchanging the second and the fourth position. -/
lemma sum4_second_fourth (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        exact Finset.sum_comm

/-- The covariant derivative of the normal along the slice, `(∇_c n)^A`. -/
noncomputable def connDN (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (c : Fin 3) (A : Fin 4) (x : Coords3) : ℝ :=
  pd3 c (fun y => n y A) x
    + ∑ C : Fin 4, ∑ D : Fin 4, christoffel g A C D (ι x) * jac34 ι x C c * n x D

/-- The Weingarten relation: the tangential components of the covariant derivative of the normal
are the second fundamental form, `⟨∇_c n, J_b⟩ = K_{cb}`. -/
lemma gip_connDN_jac (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b = 0) (b c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connDN g ι n c A x * jac34 ι x B b)
      = secondFundForm g ι n x c b := by
  -- the three pieces of the derivative of `g(n, J_b)` along the slice
  set P : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    pd3 c (fun y => g (ι y) A B) x * n x A * jac34 ι x B b with hP
  set Q : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * pd3 c (fun y => n y A) x * jac34 ι x B b with hQ
  set R : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * n x A * pd3 c (fun y => jac34 ι y B b) x with hR
  -- the two pieces of the Christoffel contraction of the metric
  set part1 : ℝ := ∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
    christoffel g F E a (ι x) * g (ι x) F d * jac34 ι x E c * n x a * jac34 ι x d b with hpart1
  set part2 : ℝ := ∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
    christoffel g F E d (ι x) * g (ι x) a F * jac34 ι x E c * n x a * jac34 ι x d b with hpart2
  -- the Christoffel part of the goal's left side, summed outwards
  set T1 : ℝ := ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
    g (ι x) A B * christoffel g A C D (ι x) * jac34 ι x C c * n x D * jac34 ι x B b with hT1
  -- the derivative of `g(n, J_b)` vanishes, since the normal is orthogonal to the frame
  have hzero : P + Q + R = 0 := by
    have h := pd3_gip_jac_eq_zero hs hx hι hn hnorm b c
    have hsplit : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (pd3 c (fun y => n y A) x * jac34 ι x B b
          + n x A * pd3 c (fun y => jac34 ι y B b) x)) = Q + R := by
      rw [hQ, hR]
      simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
    rw [hP]
    linarith [h, hsplit]
  -- metric compatibility splits `P` into the two Christoffel contractions
  have hPsplit : P = part1 + part2 := by
    rw [hP, hpart1, hpart2,
      pd3_metric_gip_split (hs := hs) (hx := hx) (hι := hι) (u := fun A => n x A)
        (v := fun B => jac34 ι x B b) (c := c)]
    simp only [add_mul, Finset.sum_add_distrib]
  -- the same two pieces, read as the Christoffel part of `⟨∇n, J_b⟩`
  have hT1part1 : T1 = part1 := by
    rw [hT1, hpart1, sum4_outer_inner]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    ring
  -- the first term of `R` is `-K`, the second is `part2`
  have hK : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * connD g ι c b B x)
      = - secondFundForm g ι n x c b := by
    rw [secondFundForm_eq_connD, neg_neg]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [metric_symm hs hx v u]
    ring
  have hRpart2 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A *
        (∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g B C D (ι x) * jac34 ι x C c * jac34 ι x D b)) = part2 := by
    rw [hpart2]
    simp only [Finset.mul_sum]
    rw [sum4_second_fourth]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    ring
  have hpd : ∀ B : Fin 4, pd3 c (fun y => jac34 ι y B b) x
      = connD g ι c b B x - ∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g B C D (ι x) * jac34 ι x C c * jac34 ι x D b := by
    intro B
    simp only [connD]
    ring
  have hR2 : R = - secondFundForm g ι n x c b - part2 := by
    rw [hR, ← hK, ← hRpart2]
    simp only [hpd, mul_sub, Finset.sum_sub_distrib]
  -- the goal's left side is `Q + T1`
  have hgoal : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connDN g ι n c A x * jac34 ι x B b)
      = Q + T1 := by
    rw [hQ, hT1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [connDN, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hgoal]
  linarith [hzero, hPsplit, hT1part1, hR2]

/-- The normal component of the covariant derivative of the normal vanishes, `⟨∇_c n, n⟩ = 0`:
the derivative of the normalisation `g(n, n) = -1`. -/
lemma gip_connDN_normal (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (hunit : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connDN g ι n c A x * n x B) = 0 := by
  set Pn : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    pd3 c (fun y => g (ι y) A B) x * n x A * n x B with hPn
  set Qn : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * pd3 c (fun y => n y A) x * n x B with hQn
  set R2 : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * n x A * pd3 c (fun y => n y B) x with hR2
  set part1n : ℝ := ∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
    christoffel g F E a (ι x) * g (ι x) F d * jac34 ι x E c * n x a * n x d with hp1
  set part2n : ℝ := ∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
    christoffel g F E d (ι x) * g (ι x) a F * jac34 ι x E c * n x a * n x d with hp2
  set T1n : ℝ := ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
    g (ι x) A B * christoffel g A C D (ι x) * jac34 ι x C c * n x D * n x B with hT1n
  -- the derivative of `g(n, n)` vanishes
  have hzero : Pn + Qn + R2 = 0 := by
    have h := pd3_gip_normal_eq_zero hs hx hι hn hunit c
    have hsplit : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (pd3 c (fun y => n y A) x * n x B + n x A * pd3 c (fun y => n y B) x)) = Qn + R2 := by
      rw [hQn, hR2]
      simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
    rw [hPn]
    linarith [h, hsplit]
  -- the two halves of the derivative of the normal agree
  have hR2eq : R2 = Qn := by
    rw [hR2, hQn]
    have hswap : (∑ A : Fin 4, ∑ B : Fin 4,
          g (ι x) A B * n x A * pd3 c (fun y => n y B) x)
        = ∑ B : Fin 4, ∑ A : Fin 4,
          g (ι x) A B * n x A * pd3 c (fun y => n y B) x := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [metric_symm hs hx v u]
    ring
  -- metric compatibility splits `Pn` into the two Christoffel contractions
  have hPsplit : Pn = part1n + part2n := by
    rw [hPn, hp1, hp2,
      pd3_metric_gip_split (hs := hs) (hx := hx) (hι := hι) (u := fun A => n x A)
        (v := fun B => n x B) (c := c)]
    simp only [add_mul, Finset.sum_add_distrib]
  -- with both slots equal to the normal, the two contractions are the same
  have hpart2eq : part2n = part1n := by
    rw [hp2, hp1]
    have hswap : (∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          christoffel g F E d (ι x) * g (ι x) a F * jac34 ι x E c * n x a * n x d)
        = ∑ d : Fin 4, ∑ a : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          christoffel g F E d (ι x) * g (ι x) a F * jac34 ι x E c * n x a * n x d :=
      Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    rw [metric_symm hs hx v F]
    ring
  -- the Christoffel part of the goal is the first contraction
  have hT1part1 : T1n = part1n := by
    rw [hT1n, hp1, sum4_outer_inner]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    ring
  have hgoal : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connDN g ι n c A x * n x B)
      = Qn + T1n := by
    rw [hQn, hT1n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [connDN, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hgoal]
  linarith [hzero, hPsplit, hpart2eq, hT1part1, hR2eq]

/-- The Weingarten equation in vector form: the covariant derivative of the normal is the second
fundamental form with its frame index raised,
`∇_c n = Σ_a (h⁻¹ K_c·)_a J_a`.

The frame decomposition writes any vector as its tangential part plus its normal part; the two
pairings proved above give the tangential coefficients `K_cb` and kill the normal one. -/
lemma connDN_eq_secondFundForm (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (c : Fin 3) :
    (fun A : Fin 4 => connDN g ι n c A x)
      = Matrix.mulVec (jac34 ι x) (fun a : Fin 3 =>
          ∑ b : Fin 3, ginv3 (inducedMetric g ι) x a b * secondFundForm g ι n x c b) := by
  have hnormFin : ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * jac34 ι x B b = 0 :=
    mem_of_mem_nhds hnorm
  have hunitFin : gip g (ι x) (n x) (n x) = -1 := mem_of_mem_nhds hunit
  have hw := vec_eq_frame_sum hs ι n x hx himm hnormFin hunitFin
    (fun A : Fin 4 => connDN g ι n c A x)
  -- the tangential coefficients of the covariant derivative of the normal
  have h1 : Matrix.mulVec (Matrix.transpose (jac34 ι x))
        (Matrix.mulVec (g (ι x)) (fun A : Fin 4 => connDN g ι n c A x))
      = fun b : Fin 3 => secondFundForm g ι n x c b := by
    funext b
    have hgip := gip_connDN_jac hs hx hι hn hnorm b c
    rw [← hgip]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [metric_symm hs hx v u]
    ring
  -- the normal coefficient vanishes
  have h2 : dotProduct (n x)
        (Matrix.mulVec (g (ι x)) (fun A : Fin 4 => connDN g ι n c A x)) = 0 := by
    have hnorm0 := gip_connDN_normal hs hx hι hn hunit c
    rw [← hnorm0]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [metric_symm hs hx v u]
    ring
  rw [hw, h1, h2]
  simp only [zero_smul, sub_zero]
  rfl

end WeakCosmicCensorship

end
