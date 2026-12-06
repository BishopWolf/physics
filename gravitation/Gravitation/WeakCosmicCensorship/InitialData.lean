/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib

/-!
# Initial data on a three-dimensional slice

Spatial metrics, their Christoffel symbols and curvature, and the constraint functionals of the three-dimensional chart.

## i. Overview

The initial-data side of the development lives on `ℝ³`.  This module records the spatial metric as a matrix field, its inverse, the induced inner product, the Riemannian condition, the chart Christoffel symbols, the chart Riemann tensor and the covariant derivative of a symmetric two-tensor, together with the Hamiltonian and momentum constraint functionals built from them.

## ii. Key results

- `Coords3`
- `Field3`
- `dir3`
- `pd3`
- `euclidean3`
- `ginv3`
- `gip3`
- `IsRiemannian3`
- `christoffel3`
- `riemann3`

## iii. Table of contents

- `A. Declarations`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open scoped Matrix
open Set

namespace WeakCosmicCensorship

abbrev Coords3 := Fin 3 → ℝ
abbrev Field3 := Coords3 → Matrix (Fin 3) (Fin 3) ℝ

noncomputable def dir3 (a : Fin 3) : Coords3 := Pi.single a 1
noncomputable def pd3 (a : Fin 3) (f : Coords3 → ℝ) (x : Coords3) : ℝ :=
  fderiv ℝ f x (dir3 a)

def euclidean3 : Field3 := fun _ => 1
noncomputable def ginv3 (h : Field3) (x : Coords3) : Matrix (Fin 3) (Fin 3) ℝ := (h x)⁻¹
noncomputable def gip3 (h : Field3) (x : Coords3) (u v : Coords3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, h x a b * u a * v b

def IsRiemannian3 (h : Field3) : Prop :=
  ∀ x : Coords3, ∀ v : Coords3, v ≠ 0 → 0 < gip3 h x v v

noncomputable def christoffel3 (h : Field3) (a b c : Fin 3) (x : Coords3) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 3, ginv3 h x a d *
    (pd3 b (fun y => h y d c) x + pd3 c (fun y => h y b d) x - pd3 d (fun y => h y b c) x)

noncomputable def riemann3 (h : Field3) (a b c d : Fin 3) (x : Coords3) : ℝ :=
  pd3 c (christoffel3 h a d b) x - pd3 d (christoffel3 h a c b) x
    + (∑ e : Fin 3, christoffel3 h a c e x * christoffel3 h e d b x)
    - (∑ e : Fin 3, christoffel3 h a d e x * christoffel3 h e c b x)

noncomputable def ricci3 (h : Field3) (b d : Fin 3) (x : Coords3) : ℝ :=
  ∑ a : Fin 3, riemann3 h a b a d x

noncomputable def scalarCurvature3 (h : Field3) (x : Coords3) : ℝ :=
  ∑ b : Fin 3, ∑ d : Fin 3, ginv3 h x b d * ricci3 h b d x

noncomputable def covDeriv3 (h k : Field3) (a b c : Fin 3) (x : Coords3) : ℝ :=
  pd3 a (fun y => k y b c) x
    - ∑ d : Fin 3, christoffel3 h d a b x * k x d c
    - ∑ d : Fin 3, christoffel3 h d a c x * k x b d

noncomputable def tr3 (h k : Field3) (x : Coords3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ginv3 h x a b * k x a b

noncomputable def kNormSq3 (h k : Field3) (x : Coords3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
    ginv3 h x a c * ginv3 h x b d * k x a b * k x c d

def HamiltonianConstraint (h k : Field3) : Prop :=
  ∀ x : Coords3, scalarCurvature3 h x + (tr3 h k x) ^ 2 - kNormSq3 h k x = 0

def MomentumConstraint (h k : Field3) : Prop :=
  ∀ x : Coords3, ∀ b : Fin 3,
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x)
      - pd3 b (fun y => tr3 h k y) x = 0

def IsSymmetric3 (k : Field3) : Prop :=
  ∀ x : Coords3, ∀ a b : Fin 3, k x a b = k x b a

noncomputable def weightedSize3 (k : ℕ) (δ : ℝ) (F : Field3) : ENNReal :=
  ∑ n : Fin (k + 1), ∑ a : Fin 3, ∑ b : Fin 3,
    ⨆ x : Coords3,
      ENNReal.ofReal (Real.rpow (1 + ‖x‖) (δ + ((n : ℕ) : ℝ))) *
        ENNReal.ofReal ‖iteratedFDeriv ℝ (n : ℕ) (fun y => F y a b) x‖

structure IsAFInitialData (h k : Field3) : Prop where
  smooth_h : ∀ a b : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => h x a b)
  smooth_k : ∀ a b : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => k x a b)
  riemannian : IsRiemannian3 h
  symmetric : IsSymmetric3 k
  hamiltonian : HamiltonianConstraint h k
  momentum : MomentumConstraint h k
  decay_h : weightedSize3 3 1 (fun x => h x - euclidean3 x) < ⊤
  decay_k : weightedSize3 3 2 k < ⊤

end WeakCosmicCensorship

end
