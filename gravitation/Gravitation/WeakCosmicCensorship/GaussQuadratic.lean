/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.WeakCosmicCensorship.PullbackCurvature

/-!
# The quadratic term of the Gauss equation in frame form

The ambient pairing of two covariant derivatives of the frame is the slice pairing of the two
induced Christoffel columns minus the product of the two second fundamental form entries.  Together
with the pullback bridge this is the quadratic content that the Gauss equation needs, and it is
stated entirely in terms of quantities that make sense at `ContDiffAt ℝ 2` of the embedding.

## i. Overview

The Gauss formula writes each ambient covariant derivative of the frame as a combination of frame
columns plus the second fundamental form times the normal.  Substituting that in the ambient pairing
splits it into four terms: the frame-frame term is the induced metric pairing of the slice
Christoffel columns, the two mixed terms vanish because the normal is orthogonal to every frame
column, and the normal-normal term is minus the product of the two second fundamental form entries,
because the normal is unit timelike.

The proof therefore needs only the bilinearity of the pairing, the two orthogonality facts that the
slice already carries, and the identification of the frame pairing with the induced metric.

## ii. Key results

- `gip_connD_connD` -- the quadratic identity: the ambient pairing of `connD` along two slice
  directions is the induced-metric contraction of the two Christoffel columns minus the product of
  the two second fundamental form entries
- `gip_mulVec_right` -- the pairing of a vector against a vector in the span of the frame, as a sum
  over frame columns
- `gip_jac_cols` -- two frame columns pair to the induced metric
- `gip_normal_jac` -- the unit normal is orthogonal to every frame column
- `gip_comm`, `gip_add_left`, `gip_add_right` -- symmetry and bilinearity of the pairing

## iii. Table of contents

- Bilinearity and symmetry of the pairing
- The normal is orthogonal to the frame
- Pairing with a vector in the span of the frame
- The quadratic identity

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* R. K. Sachs and H. Wu, *General Relativity for Mathematicians*, Springer, 1977. [ref: sachs_wu]
-/

@[expose] public section

open Set
open StrongCosmicCensorship
open scoped Matrix

namespace WeakCosmicCensorship

/-! ## A. Bilinearity and symmetry of the pairing -/

/-- The ambient pairing is additive in its first argument. -/
lemma gip_add_left (g : MetricField) (x : Coords) (u v w : Coords) :
    gip g x (u + v) w = gip g x u w + gip g x v w := by
  simp only [gip, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- The ambient pairing is additive in its second argument. -/
lemma gip_add_right (g : MetricField) (x : Coords) (u v w : Coords) :
    gip g x u (v + w) = gip g x u v + gip g x u w := by
  simp only [gip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The ambient pairing is symmetric, because the metric is. -/
lemma gip_comm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) (x : Coords)
    (hx : x ∈ U) (u v : Coords) : gip g x u v = gip g x v u := by
  simp only [gip]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [metric_symm hs hx a b]
  ring

/-! ## B. The normal is orthogonal to the frame -/

/-- The unit normal is `g`-orthogonal to every Jacobian column. -/
lemma gip_normal_jac {U : Set Coords} {g : MetricField} (_hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (_hx : ι x ∈ U)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0) (b : Fin 3) :
    gip g (ι x) (n x) (fun A => jac34 ι x A b) = 0 := by
  simpa only [gip] using hnorm b

/-! ## C. Pairing with a vector in the span of the frame -/

/-- Pairing a vector with a vector in the span of the frame, as a sum over the frame columns. -/
lemma gip_mulVec_right {U : Set Coords} {g : MetricField} (_hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (_hx : ι x ∈ U) (u : Coords) (Y : Fin 3 → ℝ) :
    gip g (ι x) u ((jac34 ι x).mulVec Y)
      = ∑ e : Fin 3, Y e * gip g (ι x) u (fun A => jac34 ι x A e) := by
  simp only [gip, Matrix.mulVec, dotProduct, Finset.mul_sum]
  set F : Fin 4 → Fin 4 → Fin 3 → ℝ := fun a b e => g (ι x) a b * u a * (jac34 ι x b e * Y e)
    with hF
  set G : Fin 3 → Fin 4 → Fin 4 → ℝ := fun e a b => Y e * (g (ι x) a b * u a * jac34 ι x b e)
    with hG
  calc (∑ a, ∑ b, ∑ e, F a b e)
      = ∑ b, ∑ a, ∑ e, F a b e := Finset.sum_comm
    _ = ∑ b, ∑ e, ∑ a, F a b e := by
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ a, F a b e := Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, F a b e := by
          exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, G e a b := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => ?_
          simp only [hF, hG]
          ring

/-- Two frame columns pair to the induced metric. -/
lemma gip_jac_cols {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (f e : Fin 3) :
    gip g (ι x) (fun A => jac34 ι x A f) (fun A => jac34 ι x A e)
      = inducedMetric g ι x e f := by
  simp only [gip, inducedMetric, Matrix.of_apply]
  set F : Fin 4 → Fin 4 → ℝ := fun a b => g (ι x) a b * jac34 ι x a f * jac34 ι x b e with hF
  set G : Fin 4 → Fin 4 → ℝ := fun a b => g (ι x) a b * jac34 ι x a e * jac34 ι x b f with hG
  calc (∑ a, ∑ b, F a b)
      = ∑ b, ∑ a, F a b := Finset.sum_comm (f := fun x y => F x y)
    _ = ∑ a, ∑ b, G a b := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [hF, hG]
          rw [metric_symm hs hx y x]
          ring

/-- Pairing a vector in the span of the frame with one frame column. -/
lemma gip_jac_mulVec_col {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (X : Fin 3 → ℝ) (f : Fin 3) :
    gip g (ι x) ((jac34 ι x).mulVec X) (fun A => jac34 ι x A f)
      = ∑ e : Fin 3, X e * inducedMetric g ι x e f := by
  rw [gip_comm hs (ι x) hx, gip_mulVec_right hs ι x hx]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [gip_jac_cols hs ι x hx f e]

/-! ## D. The quadratic identity -/

/-- The quadratic content of the Gauss equation in frame form: the ambient pairing of two
covariant derivatives of the frame is the slice pairing of the two induced Christoffel columns
minus the product of the two second fundamental form entries.

Nothing is differentiated here, so `ContDiffAt ℝ 2` of the embedding suffices, which is what the
Gauss-curvature target assumes. -/
lemma gip_connD_connD {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (c a d b : Fin 3) :
    gip g (ι x) (fun A => connD g ι c a A x) (fun B => connD g ι d b B x)
      = (∑ e : Fin 3, ∑ f : Fin 3, christoffel3 (inducedMetric g ι) e c a x *
            inducedMetric g ι x e f * christoffel3 (inducedMetric g ι) f d b x)
        - secondFundForm g ι n x c a * secondFundForm g ι n x d b := by
  set X : Fin 3 → ℝ := fun e => christoffel3 (inducedMetric g ι) e c a x with hX
  set Y : Fin 3 → ℝ := fun f => christoffel3 (inducedMetric g ι) f d b x with hY
  set k1 : ℝ := secondFundForm g ι n x c a with hk1
  set k2 : ℝ := secondFundForm g ι n x d b with hk2
  have hv : (fun A => connD g ι c a A x) = (jac34 ι x).mulVec X + k1 • (n x) := by
    funext A
    have hmv : ((jac34 ι x).mulVec X) A = ∑ e : Fin 3, X e * jac34 ι x A e := by
      simp only [Matrix.mulVec]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    have hsl : (k1 • (n x)) A = k1 * n x A := rfl
    rw [Pi.add_apply, hmv, hsl, hk1, hX]
    exact gauss_formula hs ι n x hx hι himm hnorm hunit c a A
  have hw : (fun B => connD g ι d b B x) = (jac34 ι x).mulVec Y + k2 • (n x) := by
    funext B
    have hmv : ((jac34 ι x).mulVec Y) B = ∑ f : Fin 3, Y f * jac34 ι x B f := by
      simp only [Matrix.mulVec]
      exact Finset.sum_congr rfl fun f _ => mul_comm _ _
    have hsl : (k2 • (n x)) B = k2 * n x B := rfl
    rw [Pi.add_apply, hmv, hsl, hk2, hY]
    exact gauss_formula hs ι n x hx hι himm hnorm hunit d b B
  have hcross1 : gip g (ι x) ((jac34 ι x).mulVec X) (n x) = 0 := by
    rw [gip_comm hs (ι x) hx, gip_mulVec_right hs ι x hx]
    exact Finset.sum_eq_zero fun e _ => by
      rw [gip_normal_jac hs ι n x hx hnorm e, mul_zero]
  have hcross2 : gip g (ι x) (n x) ((jac34 ι x).mulVec Y) = 0 := by
    rw [gip_mulVec_right hs ι x hx]
    exact Finset.sum_eq_zero fun f _ => by
      rw [gip_normal_jac hs ι n x hx hnorm f, mul_zero]
  have hjj : gip g (ι x) ((jac34 ι x).mulVec X) ((jac34 ι x).mulVec Y)
      = ∑ e : Fin 3, ∑ f : Fin 3, X e * inducedMetric g ι x e f * Y f := by
    rw [gip_mulVec_right hs ι x hx]
    set F : Fin 3 → Fin 3 → ℝ := fun f e => Y f * (X e * inducedMetric g ι x e f) with hF
    set G : Fin 3 → Fin 3 → ℝ := fun e f => X e * inducedMetric g ι x e f * Y f with hG
    calc (∑ f, Y f * gip g (ι x) ((jac34 ι x).mulVec X) (fun A => jac34 ι x A f))
        = ∑ f, ∑ e, F f e := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [gip_jac_mulVec_col hs ι x hx X f, Finset.mul_sum]
      _ = ∑ e, ∑ f, F f e := Finset.sum_comm (f := fun x y => F x y)
      _ = ∑ e, ∑ f, G e f := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [hF, hG]
          ring
  rw [hv, hw, gip_add_left, gip_add_right, gip_add_right,
    gip_smul, gip_smul, gip_smul_right, gip_smul_right]
  rw [hjj, hcross1, hcross2, hunit, hX, hY]
  ring

end WeakCosmicCensorship
