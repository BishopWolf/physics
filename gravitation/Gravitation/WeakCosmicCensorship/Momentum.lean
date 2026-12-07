/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Divergence
public import Gravitation.WeakCosmicCensorship.PairChart

/-!
# From the Codazzi equation to the momentum constraint

The contracted Codazzi equation gives the momentum constraint of the initial data.

## i. Overview

Contracting the Codazzi identity with the inverse induced metric and summing over the trace produces exactly the momentum constraint functional of the slice.

## ii. Key results

- `covDeriv3_sub_symm`
- `codazzi_lhs_pair_exchange`
- `momentum_of_codazzi`

## iii. Table of contents

- `A. Assembling the momentum constraint from the Codazzi equation`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. Assembling the momentum constraint from the Codazzi equation

The Codazzi equation, contracted once with the induced inverse metric, reads

`(ambient curvature with one normal index) = D k - D k`,

and in vacuum the contracted curvature side vanishes.  What remains is a rewriting of the two
contraction terms: the first is the divergence `D_a k^a_b` written with the derivative index
contracted, and the second is the derivative of the trace.  Both are taken as hypotheses here. -/

/-- The mixed component of the ambient curvature that the Codazzi equation constrains, with the
normal in the last slot, rewritten so that the normal occupies the second slot instead.  By pair
exchange the two derivative slots then both carry frame indices, so no derivative of a Christoffel
symbol in the normal direction survives --- which is what makes the expansion of this side reduce to
slice data. -/
lemma codazzi_lhs_pair_exchange (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (hA1 : ∀ a b c d : Fin 4, ∀ x : Coords,
      riemannLower g a b c d x = - riemannLower g b a c d x)
    (ι n : Coords3 → Coords) (x : Coords3) (a b c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * n x D)
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g C D A B (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * n x D := by
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [riemannLower_pair_exchange g hΓ hA1 A B C D (ι x)]

/-- The antisymmetrised covariant derivative of a symmetric field, in the normal form in which the
mixed component of the ambient curvature can be compared with it term by term: the two Christoffel
terms with the derivative index in the lower pair cancel against each other, leaving the difference
of the two derivatives plus the two Christoffel terms in which the free indices sit on the field. -/
lemma covDeriv3_sub_symm {h : Field3} (hsym : IsSymmetric3 h) (k : Field3) (a b c : Fin 3)
    (x : Coords3) :
    covDeriv3 h k a b c x - covDeriv3 h k b a c x
      = pd3 a (fun y => k y b c) x - pd3 b (fun y => k y a c) x
        + (∑ d : Fin 3, christoffel3 h d b c x * k x a d)
        - (∑ d : Fin 3, christoffel3 h d a c x * k x b d) := by
  have hswap : (∑ d : Fin 3, christoffel3 h d a b x * k x d c)
      = ∑ d : Fin 3, christoffel3 h d b a x * k x d c := by
    exact Finset.sum_congr rfl fun d _ => by rw [christoffel3_symm hsym d a b]
  unfold covDeriv3
  rw [hswap]
  ring

/-- Contracting the Codazzi equation with the inverse induced metric gives the momentum
constraint of the slice. -/
lemma momentum_of_codazzi (g : MetricField) (ι n : Coords3 → Coords) (x : Coords3)
    (h k : Field3) (b : Fin 3)
    (hCodazzi : ∀ a c : Fin 3,
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * n x D)
        = covDeriv3 h k a b c x - covDeriv3 h k b a c x)
    (hvac : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * n x D)) = 0)
    (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a)
    (htrace : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x)
        = pd3 b (fun y => tr3 h k y) x) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x)
      - pd3 b (fun y => tr3 h k y) x = 0 := by
  have key : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
      (covDeriv3 h k a b c x - covDeriv3 h k b a c x)) = 0 := by
    rw [← hvac]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hCodazzi a c]
  simp only [mul_sub, Finset.sum_sub_distrib] at key
  rw [div_rewrite hg hk b, htrace] at key
  linarith

end WeakCosmicCensorship

end
