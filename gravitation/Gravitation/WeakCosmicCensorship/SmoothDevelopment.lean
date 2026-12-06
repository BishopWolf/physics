/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.CoordinateFramework
public import Gravitation.WeakCosmicCensorship.InitialData
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# A development whose unit normal is a smooth field

A development that carries its unit normal, and hence its second fundamental form, as data rather than existentially.

## i. Overview

`Development` pins the unit normal only pointwise, through an existential, so the second fundamental form is fixed only up to a pointwise sign and cannot be differentiated.  `SmoothDevelopment` puts the normal into the structure with its own smoothness, which is what the momentum constraint needs.

## ii. Key results

- `SmoothDevelopment` — A Cauchy development of a pair `(h, k)` in which the unit normal to the slice is a smooth field of the structure rather than a pointwise existential

## iii. Table of contents

- `A. Declarations`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

@[expose] public section

open scoped Matrix
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-!
# A development with a smooth unit normal

`Development` in `Definitions.Def_wcc_spacetime` carries the unit normal only as an
existential `∃ n, …` inside its `induced` field: at each point `x` the normal satisfies
`g(n x, n x) = -1` and is orthogonal to the slice, and the second fundamental form is
`k = secondFundForm g ι n`. That pins the normal pointwise only, and `n` and `-n` both
satisfy the two conditions, so `k` is determined only up to a pointwise sign. The
momentum constraint differentiates `k`, so it cannot follow from `Development`.

`SmoothDevelopment` fixes the choice: the normal is a field of the structure, with its own
smoothness, so the second fundamental form it defines has the derivatives the constraint
equations need, and the same configuration determines `h`, `k` and `n` once and for all.
-/

/-- A Cauchy development of a pair `(h, k)` in which the unit normal to the slice is a
smooth field of the structure rather than a pointwise existential. -/
structure SmoothDevelopment (h k : Field3) where
  /-- The region of spacetime covered by the development. -/
  U : Set Coords
  /-- The spacetime metric. -/
  g : MetricField
  /-- The time-orientation vector field. -/
  T : Coords → Coords
  /-- The embedding of the slice. -/
  ι : Coords3 → Coords
  /-- The unit normal to the slice, carried as a field. -/
  n : Coords3 → Coords
  /-- The metric is a Lorentzian metric on `U`. -/
  spacetime : IsSpacetime U g
  /-- The development is a vacuum development. -/
  vacuum : IsVacuum U g
  /-- `T` is a continuous timelike vector field on `U`. -/
  timeOrient : ContinuousOn T U ∧ ∀ x ∈ U, IsTimelikeVec g x (T x)
  /-- The embedding is smooth. -/
  ι_smooth : ContDiff ℝ (⊤ : ℕ∞) ι
  /-- The embedding is injective. -/
  ι_inj : Function.Injective ι
  /-- The embedding is an immersion. -/
  ι_immersion : ∀ x : Coords3, ∀ v : Coords3, v ≠ 0 → (jac34 ι x).mulVec v ≠ 0
  /-- The slice lies in `U`. -/
  ι_maps : ∀ x, ι x ∈ U
  /-- The slice is a Cauchy hypersurface. -/
  cauchy : IsCauchyHypersurface U g (ι '' univ)
  /-- The normal is a smooth field. -/
  n_smooth : ContDiff ℝ (⊤ : ℕ∞) n
  /-- The normal is unit timelike. -/
  n_unit : ∀ x, gip g (ι x) (n x) (n x) = -1
  /-- The normal is orthogonal to the slice. -/
  n_orth : ∀ x b, ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * jac34 ι x B b = 0
  /-- The first fundamental form is the induced metric. -/
  h_eq : ∀ x a b, h x a b = inducedMetric g ι x a b
  /-- The second fundamental form is the one defined by the normal. -/
  k_eq : ∀ x a b, k x a b = secondFundForm g ι n x a b

end WeakCosmicCensorship

end
