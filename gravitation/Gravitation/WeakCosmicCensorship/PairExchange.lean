/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# Pair exchange for the chart curvature

A tensor with the antisymmetries of curvature and the Bianchi identity has equal first and second pairs.

## i. Overview

Pair exchange `R_{abcd} = R_{cdab}` is an algebraic consequence of the two antisymmetries together with the Bianchi identity.  This module isolates that combinatorial core from any statement about a particular curvature tensor.

## ii. Key results

- `pair_exchange`

## iii. Table of contents

- `A. Pair exchange from the two antisymmetries and the Bianchi identity`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* E. Gourgoulhon, *3+1 Formalism in General Relativity*, Lecture Notes in Physics 846, Springer, 2012. [ref: gourgoulhon_3p1]
-/

@[expose] public section

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## A. Pair exchange from the two antisymmetries and the Bianchi identity

An algebraic curvature tensor - a tensor antisymmetric in both pairs and satisfying the first
(algebraic) Bianchi identity - is symmetric under exchanging its two pairs.  The proof is linear
algebra: every needed index permutation is an instance of one of the three hypotheses, and the
goal is a linear combination of them. -/

lemma pair_exchange (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hA1 : ∀ a b c d, R a b c d = -R b a c d)
    (hA2 : ∀ a b c d, R a b c d = -R a b d c)
    (hB : ∀ a b c d, R a b c d + R a c d b + R a d b c = 0)
    (a b c d : Fin 4) : R a b c d = R c d a b := by
  have b0 := hB a b c d
  have b1 := hB a b d c
  have b2 := hB a c b d
  have b3 := hB a c d b
  have b4 := hB a d b c
  have b5 := hB a d c b
  have b6 := hB b a c d
  have b7 := hB b a d c
  have b8 := hB b c a d
  have b9 := hB b c d a
  have b10 := hB b d a c
  have b11 := hB b d c a
  have b12 := hB c a b d
  have b13 := hB c a d b
  have b14 := hB c b a d
  have b15 := hB c b d a
  have b16 := hB c d a b
  have b17 := hB c d b a
  have b18 := hB d a b c
  have b19 := hB d a c b
  have b20 := hB d b a c
  have b21 := hB d b c a
  have b22 := hB d c a b
  have b23 := hB d c b a
  have A1_0 := hA1 a b c d
  have A1_1 := hA1 a b d c
  have A1_2 := hA1 a c b d
  have A1_3 := hA1 a c d b
  have A1_4 := hA1 a d b c
  have A1_5 := hA1 a d c b
  have A1_6 := hA1 b a c d
  have A1_7 := hA1 b a d c
  have A1_8 := hA1 b c a d
  have A1_9 := hA1 b c d a
  have A1_10 := hA1 b d a c
  have A1_11 := hA1 b d c a
  have A1_12 := hA1 c a b d
  have A1_13 := hA1 c a d b
  have A1_14 := hA1 c b a d
  have A1_15 := hA1 c b d a
  have A1_16 := hA1 c d a b
  have A1_17 := hA1 c d b a
  have A1_18 := hA1 d a b c
  have A1_19 := hA1 d a c b
  have A1_20 := hA1 d b a c
  have A1_21 := hA1 d b c a
  have A1_22 := hA1 d c a b
  have A1_23 := hA1 d c b a
  have A2_0 := hA2 a b c d
  have A2_1 := hA2 a b d c
  have A2_2 := hA2 a c b d
  have A2_3 := hA2 a c d b
  have A2_4 := hA2 a d b c
  have A2_5 := hA2 a d c b
  have A2_6 := hA2 b a c d
  have A2_7 := hA2 b a d c
  have A2_8 := hA2 b c a d
  have A2_9 := hA2 b c d a
  have A2_10 := hA2 b d a c
  have A2_11 := hA2 b d c a
  have A2_12 := hA2 c a b d
  have A2_13 := hA2 c a d b
  have A2_14 := hA2 c b a d
  have A2_15 := hA2 c b d a
  have A2_16 := hA2 c d a b
  have A2_17 := hA2 c d b a
  have A2_18 := hA2 d a b c
  have A2_19 := hA2 d a c b
  have A2_20 := hA2 d b a c
  have A2_21 := hA2 d b c a
  have A2_22 := hA2 d c a b
  have A2_23 := hA2 d c b a
  linarith

end WeakCosmicCensorship

end
