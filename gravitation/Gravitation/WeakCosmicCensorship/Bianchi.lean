/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# The Bianchi identity for the chart Riemann tensor

The cyclic sum of the chart Riemann tensor over three of its indices vanishes.

## i. Overview

The algebraic Bianchi identity of the chart curvature, proved directly from the definition with the symmetry of second derivatives.  It is the input that transfers pair exchange from the upper to the lowered tensor.

## ii. Key results

- `riemann_bianchi`

## iii. Table of contents

- `A. The algebraic Bianchi identity`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. The algebraic Bianchi identity

The first Bianchi identity `R^a_{bcd} + R^a_{cdb} + R^a_{dbc} = 0` is algebraic: after unfolding,
both the six derivative terms and the six quadratic terms telescope once the Christoffel symbol is
known to be symmetric in its lower pair.  No case split on the index values is needed; supplying the
three derivative identities and the three sum identities explicitly is enough for `ring` to close. -/

lemma riemann_bianchi (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by
  have p1 : pd c (fun y => christoffel g a d b y) x
      = pd c (fun y => christoffel g a b d y) x := by
    congr 1
    funext y
    exact hΓ y a d b
  have p2 : pd d (fun y => christoffel g a c b y) x
      = pd d (fun y => christoffel g a b c y) x := by
    congr 1
    funext y
    exact hΓ y a c b
  have p3 : pd b (fun y => christoffel g a d c y) x
      = pd b (fun y => christoffel g a c d y) x := by
    congr 1
    funext y
    exact hΓ y a d c
  have e1 : (∑ e : Fin 4, christoffel g a c e x * christoffel g e d b x)
      = ∑ e : Fin 4, christoffel g a c e x * christoffel g e b d x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x e d b]
  have e2 : (∑ e : Fin 4, christoffel g a d e x * christoffel g e c b x)
      = ∑ e : Fin 4, christoffel g a d e x * christoffel g e b c x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x e c b]
  have e3 : (∑ e : Fin 4, christoffel g a b e x * christoffel g e d c x)
      = ∑ e : Fin 4, christoffel g a b e x * christoffel g e c d x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x e d c]
  simp only [riemann, p1, p2, p3, e1, e2, e3]
  ring

end WeakCosmicCensorship

end
