/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil

The formal statement of the platform theorem
`WeakCosmicCensorship.gauss_curvature_lowered_c3`, published as theorem id `dc075b66`.

This is the corrected form of `gauss_curvature_lowered` (`0283a848`, superseded): the same identity
with both sides $(0,4)$ tensors on the slice, but with the immersion required to be three times
differentiable at the point instead of twice.  At `ContDiffAt ℝ 2` the right-hand side is not the
one the identity needs, because `riemann3` differentiates the chart Christoffel symbols of the
induced metric and those are differentiable only when the second derivatives of the immersion are;
the counterexample is `scripts/checks/check_gauss_lowered_c3.py`.
-/

import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The Gauss equation for a hypersurface, with both sides lowered, at the third-order regularity
the intrinsic term needs. -/
theorem gauss_curvature_lowered_c3 (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (∑ e : Fin 3, inducedMetric g ι x a e * riemann3 (inducedMetric g ι) e b c d x)
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c := by sorry

end WeakCosmicCensorship
