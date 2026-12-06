/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# Symmetries of the chart Riemann tensor

Antisymmetry in the last pair of indices and the resulting quadratic identity for the double contraction.

## i. Overview

`riemann` is written as a difference of two derivatives plus a pair of quadratic terms, so exchanging the last two indices is manifestly a sign change and needs no hypothesis.  Writing the contraction of two such tensors in terms of the symmetrised combination then makes the quadratic part a difference of squares.

## ii. Key results

- `riemann_antisymm_last`
- `riemannLower_antisymm_last`
- `contraction_quadratic`

## iii. Table of contents

- `A. Antisymmetry of the chart Riemann tensor in its last two indices`
- `B. The quadratic part of the double contraction`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. Antisymmetry of the chart Riemann tensor in its last two indices

`riemann g a b c d x` is `∂_c Γ^a_{db} - ∂_d Γ^a_{cb}` plus a pair of quadratic terms that
swaps with `c` and `d`, so exchanging `c` and `d` is manifestly a sign change and needs no
hypothesis.  Antisymmetry in the *first* two indices is a different matter: it is equivalent to
metric compatibility and needs the `∂Γ` expansion. -/

lemma riemann_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x = - riemann g a b d c x := by
  simp only [riemann]
  ring

lemma riemannLower_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = - riemannLower g a b d c x := by
  simp only [riemannLower]
  calc ∑ e : Fin 4, g x a e * riemann g e b c d x
      = ∑ e : Fin 4, -(g x a e * riemann g e b d c x) :=
        Finset.sum_congr rfl fun e _ => by rw [riemann_antisymm_last, mul_neg]
    _ = - ∑ e : Fin 4, g x a e * riemann g e b d c x := by
        simp [Finset.sum_neg_distrib]

/-! ## B. The quadratic part of the double contraction

Contracting the quadratic term of the Gauss equation with the induced inverse metric gives
`(tr k)^2 - k·k`, which is the extrinsic part of `2G_nn`.  The identity is pure algebra in `k`,
using only that `k` and the induced inverse metric are symmetric; with three dimensions it can be
checked by expanding the sums into their nine-terms and closing by `ring`. -/

lemma contraction_quadratic (h k : Field3) (x : Coords3)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x a c * ginv3 h x b d * (k x a c * k x b d - k x a d * k x b c))
      = (tr3 h k x) ^ 2 - kNormSq3 h k x := by
  simp only [tr3, kNormSq3, Fin.sum_univ_three]
  simp only [hk 1 0, hk 2 0, hk 2 1, hg 1 0, hg 2 0, hg 2 1]
  ring

end WeakCosmicCensorship

end
