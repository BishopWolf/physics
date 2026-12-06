/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Symmetry

/-!
# From the Gauss equation to the Hamiltonian constraint

Contracting the Gauss equation twice with the inverse induced metric gives the Hamiltonian constraint of the slice.

## i. Overview

The double contraction of the Gauss identity kills the intrinsic term into the scalar curvature of the slice and turns the quadratic term into the square of the trace of the second fundamental form minus its squared norm.

## ii. Key results

- `hamiltonian_of_gauss`

## iii. Table of contents

- `A. Assembling the Hamiltonian constraint from the Gauss equation`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. Assembling the Hamiltonian constraint from the Gauss equation

The Gauss equation, contracted twice with the induced inverse metric, reads

`(ambient curvature contracted with the frame) = ³R + (tr k)² - k·k`.

The right-hand side splits into the intrinsic scalar curvature and the quadratic term that
`contraction_quadratic` evaluates.  What is left is the ambient side: in vacuum the doubly
contracted curvature vanishes, which is the hypothesis `hvac` below, and the intrinsic side needs
the double contraction of `riemann3` to be the scalar curvature, which is `hscalar`.  With those
two facts the constraint is pure algebra. -/

/-- Contracting the Gauss equation twice with the inverse induced metric gives the Hamiltonian
constraint, once the intrinsic term is recognised as the scalar curvature and the normal
contraction of the Einstein tensor is known to vanish. -/
lemma hamiltonian_of_gauss (g : MetricField) (ι _n : Coords3 → Coords) (x : Coords3)
    (h k : Field3)
    (hGauss : ∀ a b c d : Fin 3,
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = (∑ e : Fin 3, h x a e * riemann3 h e b c d x)
          + (k x a c * k x b d - k x a d * k x b c))
    (hvac : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d *
          (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d)) = 0)
    (hscalar : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d * (∑ e : Fin 3, h x a e * riemann3 h e b c d x)) = scalarCurvature3 h x)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    scalarCurvature3 h x + (tr3 h k x) ^ 2 - kNormSq3 h k x = 0 := by
  have key : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x a c * ginv3 h x b d *
        ((∑ e : Fin 3, h x a e * riemann3 h e b c d x)
          + (k x a c * k x b d - k x a d * k x b c))) = 0 := by
    rw [← hvac]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hGauss a b c d]
  simp only [mul_add, Finset.sum_add_distrib] at key
  rw [hscalar, contraction_quadratic h k x hg hk] at key
  linarith

end WeakCosmicCensorship

end
