/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# Divergences on the slice

Rewriting a chart divergence, symmetry of the covariant derivative of a symmetric two-tensor, and the summation identity the momentum constraint uses.

## i. Overview

The momentum constraint is the divergence of the second fundamental form minus the gradient of its trace.  This module supplies the summation manipulations that turn the coordinate expression of that divergence into the form the constraint takes.

## ii. Key results

- `covDeriv3_symm` — The covariant derivative of a symmetric field is symmetric in the two differentiated slots
- `sum_swap_prod` — Swapping the two summation variables of a double sum over `Fin 3`
- `div_rewrite` — The divergence of `k` written with the derivative index contracted equals the divergence written with the derivative in the second slot, when `k` and the induced inverse metric are symmetric

## iii. Table of contents

- `A. Declarations`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

variable {h : Field3} {k : Field3} {x : Coords3}

/-- The covariant derivative of a symmetric field is symmetric in the two differentiated slots. -/
lemma covDeriv3_symm (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a) (a b c : Fin 3) :
    covDeriv3 h k a b c x = covDeriv3 h k a c b x := by
  have h1 : pd3 a (fun y => k y b c) x = pd3 a (fun y => k y c b) x := by
    congr 1
    funext y
    exact hk y b c
  have e1 : (∑ d : Fin 3, christoffel3 h d a b x * k x d c)
      = ∑ d : Fin 3, christoffel3 h d a b x * k x c d :=
    Finset.sum_congr rfl fun d _ => by rw [hk x d c]
  have e2 : (∑ d : Fin 3, christoffel3 h d a c x * k x b d)
      = ∑ d : Fin 3, christoffel3 h d a c x * k x d b :=
    Finset.sum_congr rfl fun d _ => by rw [hk x b d]
  simp only [covDeriv3, h1, e1, e2]
  ring

/-- Swapping the two summation variables of a double sum over `Fin 3`. -/
lemma sum_swap_prod (f : Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ c : Fin 3, f a c) = ∑ a : Fin 3, ∑ c : Fin 3, f c a := by
  rw [Finset.sum_comm]

/-- The divergence of `k` written with the derivative index contracted equals the divergence
written with the derivative in the second slot, when `k` and the induced inverse metric are
symmetric.  This is the `hdiv` hypothesis of the momentum assembly. -/
lemma div_rewrite (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a) (b : Fin 3) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k a b c x)
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x := by
  calc (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k a b c x)
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x c a * covDeriv3 h k c b a x :=
        sum_swap_prod (fun a c => ginv3 h x a c * covDeriv3 h k a b c x)
    _ = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hg a c, covDeriv3_symm hk c b a]

end WeakCosmicCensorship

end
