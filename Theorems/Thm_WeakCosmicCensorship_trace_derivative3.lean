-- DEPRECATED.  The statement below assumes symmetry of `h` at the point only, while the proof needs
-- it as a function near `x`; the target (`d35af1ab`) is deprecated on the platform.  The corrected
-- statement is `Thm_WeakCosmicCensorship_trace_derivative3_symm.lean` (`d579d2e5`).
import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The chart derivative of the trace of a symmetric two-tensor is the trace of its covariant
derivative. -/
theorem trace_derivative3 (h k : Field3) (x : Coords3)
    (hh : ∀ a c : Fin 3, ContDiffAt ℝ 1 (fun y => h y a c) x)
    (hk : ∀ a c : Fin 3, ContDiffAt ℝ 1 (fun y => k y a c) x)
    (hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a) (b : Fin 3) :
    pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x := by
  sorry

end WeakCosmicCensorship
