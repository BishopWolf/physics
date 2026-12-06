-- DEPRECATED.  The statement below assumes `ContDiffAt ℝ 2 ι x`, and at that regularity its
-- right-hand side is not the one the identity needs: `riemann3` differentiates the chart
-- Christoffel symbols of the induced metric, and those are differentiable at the point only when
-- the second derivatives of the immersion are.  At `ContDiffAt 2` the induced metric is `C¹`, so
-- `∂h` can have a kink at the point and Lean's `pd3` there is the junk value `0`; the counterexample
-- is `scripts/checks/check_gauss_lowered_c3.py`.  The target (`0283a848`) is deprecated on the
-- platform.  The corrected statement is `Thm_WeakCosmicCensorship_gauss_curvature_lowered_c3.lean`.
/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil

The formal statement of the platform theorem `WeakCosmicCensorship.gauss_curvature_lowered`.
Both sides are $(0,4)$ tensors on the slice: the intrinsic term carries its first index lowered
by the induced metric.
-/

import Mathlib
import Definitions.Def_wcc_spacetime
open Set StrongCosmicCensorship

theorem WeakCosmicCensorship.gauss_curvature_lowered (U : Set Coords) (g : MetricField)
    (hs : IsSpacetime U g) (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (WeakCosmicCensorship.jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * WeakCosmicCensorship.jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * WeakCosmicCensorship.jac34 ι x A a
        * WeakCosmicCensorship.jac34 ι x B b * WeakCosmicCensorship.jac34 ι x C c
        * WeakCosmicCensorship.jac34 ι x D d)
      = (∑ e : Fin 3, WeakCosmicCensorship.inducedMetric g ι x a e
          * WeakCosmicCensorship.riemann3 (WeakCosmicCensorship.inducedMetric g ι) e b c d x)
        + WeakCosmicCensorship.secondFundForm g ι n x a c
          * WeakCosmicCensorship.secondFundForm g ι n x b d
        - WeakCosmicCensorship.secondFundForm g ι n x a d
          * WeakCosmicCensorship.secondFundForm g ι n x b c := by sorry
