import Mathlib
import Definitions.Def_WCC_SmoothDevelopment
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem gauss_codazzi_constraints_smooth (h k : Field3) (D : SmoothDevelopment h k) :
    HamiltonianConstraint h k ∧ MomentumConstraint h k := by sorry
end WeakCosmicCensorship
