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

/-!
# Symmetries of the chart Riemann tensor

Antisymmetry in the last and in the first pair of indices, and the resulting quadratic identity for
the double contraction.

## i. Overview

`riemann` is written as a difference of two derivatives plus a pair of quadratic terms, so exchanging the last two indices is manifestly a sign change and needs no hypothesis.  Antisymmetry in the first pair is different: it is equivalent to metric compatibility, and the proof differentiates metric compatibility once more and compares the two mixed second derivatives of the metric, which commute at a `C^2` point.  Writing the contraction of two such tensors in terms of the symmetrised combination then makes the quadratic part a difference of squares.

## ii. Key results

- `riemann_antisymm_last`
- `riemannLower_antisymm_last`
- `contraction_quadratic`
- `pd_pd_g_expansion` — The second chart derivative of the metric in component form
- `riemannLower_add_expansion` — The antisymmetrised lowered Riemann tensor in the shape of that expansion
- `riemannLower_antisymm_first_c2` — Antisymmetry of the lowered Riemann tensor in its first pair

## iii. Table of contents

- `A. Antisymmetry of the chart Riemann tensor in its last two indices`
- `B. The quadratic part of the double contraction`
- `C. Antisymmetry of the lowered Riemann tensor in its first pair`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. Antisymmetry of the chart Riemann tensor in its last two indices

`riemann g a b c d x` is `∂_c Γ^a_{db} - ∂_d Γ^a_{cb}` plus a pair of quadratic terms that
swaps with `c` and `d`, so exchanging `c` and `d` is manifestly a sign change and needs no
hypothesis.  Antisymmetry in the *first* two indices is a different matter: it is equivalent to
metric compatibility and needs the `∂Γ` expansion. -/

lemma riemann_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x = - riemann g a b d c x := by
  simp only [riemann]
  ring

lemma riemannLower_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = - riemannLower g a b d c x := by
  simp only [riemannLower]
  calc ∑ e : Fin 4, g x a e * riemann g e b c d x
      = ∑ e : Fin 4, -(g x a e * riemann g e b d c x) :=
        Finset.sum_congr rfl fun e _ => by rw [riemann_antisymm_last, mul_neg]
    _ = - ∑ e : Fin 4, g x a e * riemann g e b d c x := by
        simp [Finset.sum_neg_distrib]

/-! ## B. The quadratic part of the double contraction

Contracting the quadratic term of the Gauss equation with the induced inverse metric gives
`(tr k)^2 - k·k`, which is the extrinsic part of `2G_nn`.  The identity is pure algebra in `k`,
using only that `k` and the induced inverse metric are symmetric; with three dimensions it can be
checked by expanding the sums into their nine-terms and closing by `ring`. -/

lemma contraction_quadratic (h k : Field3) (x : Coords3)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x a c * ginv3 h x b d * (k x a c * k x b d - k x a d * k x b c))
      = (tr3 h k x) ^ 2 - kNormSq3 h k x := by
  simp only [tr3, kNormSq3, Fin.sum_univ_three]
  simp only [hk 1 0, hk 2 0, hk 2 1, hg 1 0, hg 2 0, hg 2 1]
  ring

/-! ## C. Antisymmetry of the lowered Riemann tensor in its first pair

`R_{abcd} + R_{bacd} = 0` is not a formal identity: after unfolding, every `∂Γ` term is matched
against a quadratic term, and only metric compatibility makes them cancel.  The proof differentiates
metric compatibility once more, which produces the six-term expansion `pd_pd_g_expansion` of
`∂_p ∂_q g_{ασ}`, then compares the expansions for `(p, q) = (c, d)` and `(d, c)`, whose difference
vanishes because the mixed second derivatives of a `C^2` field commute.  The four `cubic_` lemmas are
the bookkeeping that brings the quadratic terms of that difference into the shape in which
`R_{abcd} + R_{bacd}` presents them, which is `riemannLower_add_expansion`. -/

/-- The second chart derivative of the metric, in component form: differentiating
`∂_q g_{ασ} = ∑_β Γ^β_{qα} g_{βσ} + ∑_β Γ^β_{qσ} g_{αβ}` with the product rule and using metric
compatibility on the remaining metric factors. -/
lemma pd_pd_g_expansion (g : MetricField) (x : Coords) (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (α σ p q : Fin 4) :
    pd p (fun y => pd q (fun z => g z α σ) y) x =
      (∑ β, pd p (christoffel g β q α) x * g x β σ)
        + (∑ β, pd p (christoffel g β q σ) x * g x α β)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p β x * g x γ σ)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p σ x * g x β γ)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p α x * g x γ β)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p β x * g x α γ) := by
  have hgD : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => (hgC2 i j).differentiableAt (by norm_num)
  rw [pd_congr_nhds p (fun y => pd q (fun z => g z α σ) y)
    (fun y => (∑ β, christoffel g β q α y * g y β σ)
      + ∑ β, christoffel g β q σ y * g y α β) x
    (pd_metric_eq_christoffel_nhds g x hdet hsym q α σ)]
  have h1 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g β q α y * g y β σ) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q α).mul (hgD β σ)
  have h2 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g β q σ y * g y α β) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q σ).mul (hgD α β)
  rw [pd_add p (fun y => ∑ β, christoffel g β q α y * g y β σ)
      (fun y => ∑ β, christoffel g β q σ y * g y α β) x h1 h2,
    pd_sum p (fun β y => christoffel g β q α y * g y β σ) x
      (fun β => (hΓD β q α).fun_mul (hgD β σ)),
    pd_sum p (fun β y => christoffel g β q σ y * g y α β) x
      (fun β => (hΓD β q σ).fun_mul (hgD α β))]
  have hβ : ∀ β : Fin 4, pd p (fun y => g y β σ) x =
      (∑ γ, christoffel g γ p β x * g x γ σ) + ∑ γ, christoffel g γ p σ x * g x β γ :=
    fun β => pd_metric_eq_christoffel (g := g) (x := x) (hdet x) hsym p β σ
  have hβ' : ∀ β : Fin 4, pd p (fun y => g y α β) x =
      (∑ γ, christoffel g γ p α x * g x γ β) + ∑ γ, christoffel g γ p β x * g x α γ :=
    fun β => pd_metric_eq_christoffel (g := g) (x := x) (hdet x) hsym p α β
  have hm1 : ∀ β : Fin 4, pd p (fun y => christoffel g β q α y * g y β σ) x =
      pd p (christoffel g β q α) x * g x β σ +
        christoffel g β q α x * ((∑ γ, christoffel g γ p β x * g x γ σ) +
          ∑ γ, christoffel g γ p σ x * g x β γ) := by
    intro β
    rw [pd_mul p (christoffel g β q α) (fun y => g y β σ) x (hΓD β q α) (hgD β σ), hβ β]
  have hm2 : ∀ β : Fin 4, pd p (fun y => christoffel g β q σ y * g y α β) x =
      pd p (christoffel g β q σ) x * g x α β +
        christoffel g β q σ x * ((∑ γ, christoffel g γ p α x * g x γ β) +
          ∑ γ, christoffel g γ p β x * g x α γ) := by
    intro β
    rw [pd_mul p (christoffel g β q σ) (fun y => g y α β) x (hΓD β q σ) (hgD α β), hβ' β]
  simp only [hm1, hm2, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

private lemma cubic_cross_one (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β d a x * christoffel g γ c b x * g x β γ) =
      (∑ β, ∑ γ, christoffel g β c b x * christoffel g γ d a x * g x γ β) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hg0 γ β]
  ring

private lemma cubic_cross_two (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (_hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β d b x * christoffel g γ c a x * g x γ β) =
      (∑ β, ∑ γ, christoffel g β c a x * christoffel g γ d b x * g x β γ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

private lemma cubic_swap_one (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β d a x * christoffel g γ c β x * g x γ b) =
      (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hg0 b β]
  ring

private lemma cubic_swap_two (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β c a x * christoffel g γ d β x * g x γ b) =
      (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hg0 b β]
  ring

private lemma cubic_swap_three (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (_hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β d b x * christoffel g γ c β x * g x a γ) =
      (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

private lemma cubic_swap_four (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (_hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β c b x * christoffel g γ d β x * g x a γ) =
      (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

/-- The commutator `∂_c ∂_d g_{ab} - ∂_d ∂_c g_{ab}` of the mixed second derivatives of the metric,
written out with the six-term expansion and the quadratic terms collected. -/
private lemma pd_pd_g_commutator_expansion (g : MetricField) (x : Coords)
    (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (a b c d : Fin 4) :
    pd c (fun y => pd d (fun z => g z a b) y) x -
        pd d (fun y => pd c (fun z => g z a b) y) x =
      (∑ β, pd c (christoffel g β d a) x * g x β b)
        + (∑ β, pd c (christoffel g β d b) x * g x a β)
        + (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x)
        + (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x)
        - (∑ β, pd d (christoffel g β c a) x * g x β b)
        - (∑ β, pd d (christoffel g β c b) x * g x a β)
        - (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x)
        - (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
  have hg0 : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x u v
  rw [pd_pd_g_expansion g x hdet hsym hgC2 hΓD a b c d,
    pd_pd_g_expansion g x hdet hsym hgC2 hΓD a b d c,
    cubic_cross_one g x a b c d hg0, cubic_cross_two g x a b c d hg0,
    cubic_swap_one g x a b c d hg0, cubic_swap_two g x a b c d hg0,
    cubic_swap_three g x a b c d hg0, cubic_swap_four g x a b c d hg0]
  ring

/-- The sum `R_{abcd} + R_{bacd}` of the lowered Riemann tensor and its first-pair exchange, in the
shape in which the commutator of the mixed second derivatives of the metric presents it. -/
lemma riemannLower_add_expansion (g : MetricField) (x : Coords)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x =
      (∑ β, pd c (christoffel g β d a) x * g x β b)
        + (∑ β, pd c (christoffel g β d b) x * g x a β)
        + (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x)
        + (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x)
        - (∑ β, pd d (christoffel g β c a) x * g x β b)
        - (∑ β, pd d (christoffel g β c b) x * g x a β)
        - (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x)
        - (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
  have hg0 : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x u v
  simp only [riemannLower, riemann, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have hs1 : ∀ (f : Fin 4 → ℝ), (∑ β, g x b β * f β) = ∑ β, f β * g x β b := by
    intro f
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hg0 b β]
    ring
  have ha1 : ∀ (f : Fin 4 → ℝ), (∑ β, g x a β * f β) = ∑ β, f β * g x a β := by
    intro f
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  simp_rw [hs1, ha1, ← Finset.mul_sum]
  ring

/-- **First-pair antisymmetry of the lowered Riemann tensor**: `R_{abcd} + R_{bacd} = 0` for a metric
that is symmetric as a function of the point, twice differentiable at `x`, whose inverse inverts it
at every point, and whose Christoffel symbols are differentiable at `x`. -/
theorem riemannLower_antisymm_first_c2 (g : MetricField) (x : Coords)
    (hsym : ∀ y : Coords, ∀ a b : Fin 4, g y a b = g y b a)
    (hinv : ∀ y : Coords, ∀ m j : Fin 4,
      ∑ a : Fin 4, ginv g y a m * g y a j = if m = j then 1 else 0)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x)
    (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 := by
  have hdet : ∀ y : Coords, IsUnit (g y).det := fun y => isUnit_det_of_inverse g hinv y
  have hcomm : pd c (fun y => pd d (fun z => g z a b) y) x -
      pd d (fun y => pd c (fun z => g z a b) y) x = 0 := by
    rw [pd_pd_comm c d (fun z => g z a b) x (hgC2 a b)]
    ring
  rw [pd_pd_g_commutator_expansion g x hdet hsym hgC2 hΓD a b c d] at hcomm
  rw [riemannLower_add_expansion g x hsym a b c d]
  exact hcomm

end WeakCosmicCensorship

end
