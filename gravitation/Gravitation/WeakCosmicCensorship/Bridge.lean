/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.SmoothDevelopment

/-!
# From a smooth development to its data

The data of a smooth development are smooth, and its induced metric and second fundamental form are the ones its fields describe.

## i. Overview

A `SmoothDevelopment` stores its slice, its normal and its forms as fields, with smoothness hypotheses attached.  This module exposes those hypotheses in the form the curvature identities consume, and identifies the stored forms with `inducedMetric` and `secondFundForm`.

## ii. Key results

- `SmoothDevelopment.contDiffAt_` — The embedding of a smooth development is twice differentiable at every point, the form in which the chart calculus of `T31Calc` consumes it
- `SmoothDevelopment.contDiffAt_n` — The normal of a smooth development is twice differentiable at every point; this is exactly what the pointwise-existential `Development` could not supply
- `SmoothDevelopment.h_eq_fun` — The first fundamental form of a smooth development is the induced metric, as functions
- `SmoothDevelopment.k_eq_fun` — The second fundamental form of a smooth development is the one defined by its normal, as functions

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

variable {h k : Field3}

/-- The embedding of a smooth development is twice differentiable at every point, the form in
which the chart calculus of `T31Calc` consumes it. -/
lemma SmoothDevelopment.contDiffAt_ι (D : SmoothDevelopment h k) (x : Coords3) :
    ContDiffAt ℝ 2 D.ι x :=
  (D.ι_smooth.contDiffAt).of_le (by exact WithTop.coe_le_coe.mpr le_top)

/-- The normal of a smooth development is twice differentiable at every point; this is exactly
what the pointwise-existential `Development` could not supply. -/
lemma SmoothDevelopment.contDiffAt_n (D : SmoothDevelopment h k) (x : Coords3) :
    ContDiffAt ℝ 2 D.n x :=
  (D.n_smooth.contDiffAt).of_le (by exact WithTop.coe_le_coe.mpr le_top)

/-- The first fundamental form of a smooth development is the induced metric, as functions. -/
lemma SmoothDevelopment.h_eq_fun (D : SmoothDevelopment h k) :
    h = inducedMetric D.g D.ι := by
  funext x a b
  exact D.h_eq x a b

/-- The second fundamental form of a smooth development is the one defined by its normal, as
functions. -/
lemma SmoothDevelopment.k_eq_fun (D : SmoothDevelopment h k) :
    k = secondFundForm D.g D.ι D.n := by
  funext x a b
  exact D.k_eq x a b

end WeakCosmicCensorship

end
