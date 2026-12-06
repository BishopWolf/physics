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
- `firstKind3`
- `christoffel3_symm`
- `sum_riemann3_mul_metric_eq_firstKind3`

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

/-- The symbol of the first kind of a three-dimensional metric: the chart Christoffel symbol
contracted with the metric itself. -/
noncomputable def firstKind3 (h : Field3) (x : Coords3) (p q r : Fin 3) : ℝ :=
  ∑ e : Fin 3, christoffel3 h e p q x * h x e r

/-- The chart Christoffel symbol of a metric field that is symmetric at every point is symmetric
in its two lower indices. -/
lemma christoffel3_symm {h : Field3} {x : Coords3} (hsym : IsSymmetric3 h) (a b c : Fin 3) :
    christoffel3 h a b c x = christoffel3 h a c b x := by
  simp only [christoffel3]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : pd3 b (fun z => h z d c) x = pd3 b (fun z => h z c d) x := by
    rw [funext (fun z => hsym z d c)]
  have h2 : pd3 c (fun z => h z b d) x = pd3 c (fun z => h z d b) x := by
    rw [funext (fun z => hsym z b d)]
  have h3 : pd3 d (fun z => h z b c) x = pd3 d (fun z => h z c b) x := by
    rw [funext (fun z => hsym z b c)]
  rw [h1, h2, h3]
  ring

/-- The symbol of the first kind is symmetric in its first two indices. -/
lemma firstKind3_symm {h : Field3} {x : Coords3} (hsym : IsSymmetric3 h) (p q r : Fin 3) :
    firstKind3 h x p q r = firstKind3 h x q p r := by
  simp only [firstKind3]
  exact Finset.sum_congr rfl fun e _ => by rw [christoffel3_symm hsym e p q]

/-- The quadratic part of the Riemann tensor, lowered with the metric, with that metric absorbed
into the symbol of the first kind. -/
private lemma firstKind3_quad_term {h : Field3} {x : Coords3} (hsym : IsSymmetric3 h)
    (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * (∑ f : Fin 3,
        christoffel3 h e c f x * christoffel3 h f d b x)
      = ∑ e : Fin 3, firstKind3 h x e c a * christoffel3 h e b d x := by
  have h1 : ∀ e : Fin 3, h x a e * (∑ f : Fin 3,
        christoffel3 h e c f x * christoffel3 h f d b x)
      = ∑ f : Fin 3, (christoffel3 h e c f x * h x e a) * christoffel3 h f d b x := by
    intro e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hsym x a e]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin 3, (∑ e : Fin 3, (christoffel3 h e c f x * h x e a)
        * christoffel3 h f d b x)
      = firstKind3 h x c f a * christoffel3 h f d b x := by
    intro f
    rw [← Finset.sum_mul]
    rfl
  simp only [h2]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [firstKind3_symm hsym c f a, christoffel3_symm hsym f d b]

/-- The Riemann tensor of a symmetric three-dimensional metric, lowered with that metric and
expanded in symbols of the first kind:
`∑ h_ae R^e{}_{bcd} = ∑ h_ae (∂_c Γ^e{}_{bd} - ∂_d Γ^e{}_{bc}) + Γ_eca Γ^e{}_{bd} - Γ_eda Γ^e{}_{bc}`.
This is the intrinsic half of the Gauss equation: the derivative part is the lowering of the
`∂Γ` part of the Riemann tensor, and the quadratic part is collected with the metric absorbed into
the symbol of the first kind. -/
lemma sum_riemann3_mul_metric_eq_firstKind3 {h : Field3} {x : Coords3} (hsym : IsSymmetric3 h)
    (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * riemann3 h e b c d x
      = ∑ e : Fin 3,
          h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + ∑ e : Fin 3, firstKind3 h x e c a * christoffel3 h e b d x
        - ∑ e : Fin 3, firstKind3 h x e d a * christoffel3 h e b c x := by
  have hd1 : ∀ e : Fin 3,
      pd3 c (christoffel3 h e d b) x = pd3 c (christoffel3 h e b d) x := by
    intro e
    have hfun : christoffel3 h e d b = christoffel3 h e b d := by
      funext y
      exact christoffel3_symm hsym e d b
    rw [hfun]
  have hd2 : ∀ e : Fin 3,
      pd3 d (christoffel3 h e c b) x = pd3 d (christoffel3 h e b c) x := by
    intro e
    have hfun : christoffel3 h e c b = christoffel3 h e b c := by
      funext y
      exact christoffel3_symm hsym e c b
    rw [hfun]
  have hexp : ∀ e : Fin 3, h x a e * riemann3 h e b c d x
      = h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + h x a e * (∑ f : Fin 3, christoffel3 h e c f x * christoffel3 h f d b x)
        - h x a e * (∑ f : Fin 3, christoffel3 h e d f x * christoffel3 h f c b x) := by
    intro e
    rw [riemann3, hd1 e, hd2 e]
    ring
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [firstKind3_quad_term hsym a b c d, firstKind3_quad_term hsym a b d c]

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

/-- The intrinsic term of the lowered Gauss equation, expanded into its derivative and quadratic
parts: the induced metric contracts the `(1,3)` curvature of the slice.  This is the shape in which
the assembly of the Gauss identity consumes `riemann3`. -/
lemma sum_metric_mul_riemann3 (h : Field3) (x : Coords3) (a b c d : Fin 3) :
    (∑ e : Fin 3, h x a e * riemann3 h e b c d x)
      = (∑ e : Fin 3, h x a e *
            (pd3 c (christoffel3 h e d b) x - pd3 d (christoffel3 h e c b) x))
        + (∑ e : Fin 3, h x a e *
            (∑ k : Fin 3, christoffel3 h e c k x * christoffel3 h k d b x))
        - (∑ e : Fin 3, h x a e *
            (∑ k : Fin 3, christoffel3 h e d k x * christoffel3 h k c b x)) := by
  simp only [riemann3, Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

end WeakCosmicCensorship

end
