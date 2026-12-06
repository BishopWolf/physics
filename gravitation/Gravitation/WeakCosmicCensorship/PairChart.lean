/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Bianchi
public import Gravitation.WeakCosmicCensorship.PairExchange
public import Gravitation.WeakCosmicCensorship.Symmetry

/-!
# Pair exchange for the lowered chart curvature

The lowered Riemann tensor inherits the Bianchi identity, so pair exchange for it needs only antisymmetry in the first pair.

## i. Overview

Lowering the first index is a linear operation, so the cyclic sum of the lowered tensor is the corresponding combination of cyclic sums, which vanish by the Bianchi identity.  Feeding that into the combinatorial pair-exchange lemma leaves antisymmetry in the first pair as the only remaining input.

## ii. Key results

- `riemannLower_bianchi`
- `riemannLower_pair_exchange` — Pair exchange for the chart curvature, with antisymmetry in the first pair as the only hypothesis beyond the metric's Christoffel symmetry

## iii. Table of contents

- `A. Pair exchange for the chart curvature`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. Pair exchange for the chart curvature

`pair_exchange` is a statement about any tensor that is antisymmetric in each pair and satisfies the
Bianchi identity.  For the chart curvature the last-pair antisymmetry is proved
(`riemannLower_antisymm_last`), and the Bianchi identity transfers from `riemann` to `riemannLower`
by linearity.  The only remaining input is antisymmetry in the first pair, which is exactly the
step that needs metric compatibility. -/

lemma riemannLower_bianchi (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x + riemannLower g a c d b x + riemannLower g a d b c x = 0 := by
  simp only [riemannLower, Fin.sum_univ_four]
  have h0 := riemann_bianchi g hΓ 0 b c d x
  have h1 := riemann_bianchi g hΓ 1 b c d x
  have h2 := riemann_bianchi g hΓ 2 b c d x
  have h3 := riemann_bianchi g hΓ 3 b c d x
  linear_combination (g x a 0) * h0 + (g x a 1) * h1 + (g x a 2) * h2 + (g x a 3) * h3

/-- Pair exchange for the chart curvature, with antisymmetry in the first pair as the only
hypothesis beyond the metric's Christoffel symmetry. -/
theorem riemannLower_pair_exchange (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (hA1 : ∀ a b c d : Fin 4, ∀ x : Coords,
      riemannLower g a b c d x = - riemannLower g b a c d x)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = riemannLower g c d a b x :=
  pair_exchange (fun a b c d => riemannLower g a b c d x) (fun a b c d => hA1 a b c d x)
    (fun a b c d => riemannLower_antisymm_last g a b c d x)
    (fun a b c d => riemannLower_bianchi g hΓ a b c d x) a b c d

end WeakCosmicCensorship

end
