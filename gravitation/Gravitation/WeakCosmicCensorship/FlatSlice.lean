/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# The chart curvature of a constant metric vanishes

For a metric independent of the coordinates the connection, the Riemann tensor and the lowered Riemann tensor all vanish identically.

## i. Overview

A constant metric has vanishing partial derivatives, hence vanishing Christoffel symbols, hence vanishing curvature.  This is the degenerate case in which the ambient side of the Gauss equation is zero for every slice.

## ii. Key results

- `pd_const`
- `christoffel_eq_zero_of_const`
- `riemann_eq_zero_of_const`
- `riemannLower_eq_zero_of_const`
- `gauss_ambient_side_eq_zero` — The ambient side of the Gauss equation vanishes for a constant metric

## iii. Table of contents

- `A. The flat-ambient side of the Gauss equation`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. The flat-ambient side of the Gauss equation

For a constant metric every chart derivative of `g` vanishes, so the Christoffel symbols, the
Riemann tensor and its lowering all vanish, and the ambient side of the Gauss equation is zero.
This is the first case of the Gauss equation: a slice of flat spacetime has
`³R = k·k - (tr k)²` with no intrinsic curvature contribution. -/

lemma pd_const (a : Fin 4) (c : ℝ) (x : Coords) : pd a (fun _ => c) x = 0 := by
  simp [pd]

lemma christoffel_eq_zero_of_const (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (x : Coords) :
    christoffel (fun _ => G) a b c x = 0 := by
  simp [christoffel, pd_const]

lemma riemann_eq_zero_of_const (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) (x : Coords) :
    riemann (fun _ => G) a b c d x = 0 := by
  have h1 : (fun y => christoffel (fun _ => G) a d b y) = fun _ => 0 :=
    funext fun y => christoffel_eq_zero_of_const G a d b y
  have h2 : (fun y => christoffel (fun _ => G) a c b y) = fun _ => 0 :=
    funext fun y => christoffel_eq_zero_of_const G a c b y
  simp [riemann, h1, h2, pd_const, christoffel_eq_zero_of_const]

lemma riemannLower_eq_zero_of_const (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4)
    (x : Coords) : riemannLower (fun _ => G) a b c d x = 0 := by
  simp [riemannLower, riemann_eq_zero_of_const]

/-- The ambient side of the Gauss equation vanishes for a constant metric. -/
lemma gauss_ambient_side_eq_zero (G : Matrix (Fin 4) (Fin 4) ℝ) (ι : Coords3 → Coords)
    (x : Coords3) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower (fun _ => G) A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d) = 0 := by
  simp [riemannLower_eq_zero_of_const]

end WeakCosmicCensorship

end
