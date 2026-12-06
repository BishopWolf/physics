/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.CoordinateFramework
public import Gravitation.WeakCosmicCensorship.InitialData

/-!
# Embedded slices of a spacetime

The Jacobian of an embedding, the induced metric and second fundamental form of a slice, and the development of a spacetime from initial data.

## i. Overview

A three-dimensional slice of the chart spacetime is described by an embedding `ι : ℝ³ → ℝ⁴` together with a unit timelike normal `n`.  This module defines the Jacobian of the embedding, the induced metric `h`, the second fundamental form `k`, and the packaged notion of a development of a spacetime from initial data.

## ii. Key results

- `jac34`
- `inducedMetric`
- `secondFundForm`
- `connD`
- `connDMat`
- `secondFundForm_eq_connD`
- `secondFundForm_eq_neg_gip`
- `IsFutureCausalVec`
- `CausalRel`
- `causalFuture`
- `futureDomainOfDependence`
- `IsNullGeodesicOn`
- `Development`
- `IsMaximalDevelopment`

## iii. Table of contents

- `A. Declarations`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open scoped Matrix
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

noncomputable def jac34 (ι : Coords3 → Coords) (x : Coords3) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun A a => pd3 a (fun y => ι y A) x

noncomputable def inducedMetric (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * jac34 ι x A a * jac34 ι x B b

noncomputable def secondFundForm (g : MetricField) (ι : Coords3 → Coords)
    (n : Coords3 → Coords) (x : Coords3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => -∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
    (pd3 a (fun y => jac34 ι y A b) x
      + ∑ C : Fin 4, ∑ D : Fin 4, christoffel g A C D (ι x) * jac34 ι x C a * jac34 ι x D b) * n x B

def IsFutureCausalVec (g : MetricField) (T : Coords → Coords) (x v : Coords) : Prop :=
  IsCausalVec g x v ∧ gip g x v (T x) < 0

def CausalRel (U : Set Coords) (g : MetricField) (T : Coords → Coords) (q p : Coords) : Prop :=
  q ∈ U ∧ p ∈ U ∧ (q = p ∨ ∃ γ : ℝ → Coords,
    (∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ U) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ τ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, IsFutureCausalVec g T (γ τ) (vel γ τ)) ∧
    γ 0 = q ∧ γ 1 = p)

def causalFuture (U : Set Coords) (g : MetricField) (T : Coords → Coords) (S : Set Coords) :
    Set Coords :=
  {p | ∃ q ∈ S, CausalRel U g T q p}

def futureDomainOfDependence (U : Set Coords) (g : MetricField) (T : Coords → Coords)
    (H B : Set Coords) : Set Coords :=
  {p ∈ causalFuture U g T H | ∀ q ∈ H, CausalRel U g T q p → q ∈ B}

def IsNullGeodesicOn (U : Set Coords) (g : MetricField) (I : Set ℝ) (γ : ℝ → Coords) : Prop :=
  IsGeodesicOn g I γ ∧ (∀ τ ∈ I, γ τ ∈ U) ∧
    (∀ τ ∈ I, gip g (γ τ) (vel γ τ) (vel γ τ) = 0) ∧ (∀ τ ∈ I, vel γ τ ≠ 0)

structure Development (h k : Field3) where
  U : Set Coords
  g : MetricField
  T : Coords → Coords
  ι : Coords3 → Coords
  spacetime : IsSpacetime U g
  vacuum : IsVacuum U g
  timeOrient : ContinuousOn T U ∧ ∀ x ∈ U, IsTimelikeVec g x (T x)
  ι_smooth : ContDiff ℝ (⊤ : ℕ∞) ι
  ι_inj : Function.Injective ι
  ι_immersion : ∀ x : Coords3, ∀ v : Coords3, v ≠ 0 → (jac34 ι x).mulVec v ≠ 0
  ι_maps : ∀ x, ι x ∈ U
  cauchy : IsCauchyHypersurface U g (ι '' univ)
  induced : ∃ n : Coords3 → Coords,
    (∀ x, gip g (ι x) (n x) (n x) = -1) ∧
    (∀ x b, ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * jac34 ι x B b = 0) ∧
    (∀ x a b, h x a b = inducedMetric g ι x a b) ∧
    (∀ x a b, k x a b = secondFundForm g ι n x a b)

def IsMaximalDevelopment (h k : Field3) (D : Development h k) : Prop :=
  ∀ D' : Development h k, ∃ F : Coords → Coords,
    MapsTo F D'.U D.U ∧ InjOn F D'.U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F D'.U ∧
    (∀ x ∈ D'.U, ∀ v w : Coords,
      gip D'.g x v w = gip D.g (F x) ((jac F x).mulVec v) ((jac F x).mulVec w)) ∧
    (∀ x : Coords3, F (D'.ι x) = D.ι x)

/-- The covariant derivative of the `a`-th Jacobian column in the `c`-th slice direction, taken
with the ambient connection: `∂_c J^A_a + Γ^A_{CD} J^C_c J^D_a`. -/
noncomputable def connD (g : MetricField) (ι : Coords3 → Coords) (c a : Fin 3) (A : Fin 4)
    (x : Coords3) : ℝ :=
  pd3 c (fun y => jac34 ι y A a) x
    + ∑ C : Fin 4, ∑ D : Fin 4, christoffel g A C D (ι x) * jac34 ι x C c * jac34 ι x D a

/-- The covariant derivative of the Jacobian along the slice, as a `4 × 3` matrix. -/
noncomputable def connDMat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun A a => connD g ι c a A x

/-- The second fundamental form is minus the normal projection of the covariant derivative of the
Jacobian. -/
lemma secondFundForm_eq_connD (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connD g ι a b A x * n x B := rfl

/-- The second fundamental form is minus the ambient inner product of the covariant derivative of
the Jacobian with the unit normal. -/
lemma secondFundForm_eq_neg_gip (g : MetricField) (ι : Coords3 → Coords)
    (n : Coords3 → Coords) (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -gip g (ι x) (fun A => connD g ι a b A x) (n x) := by
  rw [secondFundForm_eq_connD]
  simp only [gip]


end WeakCosmicCensorship

end
