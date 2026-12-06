import Mathlib
import Definitions.Def_wcc_connD

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The covariant derivative of the Jacobian is symmetric in the two slice directions. -/
theorem connD_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by
  sorry

end WeakCosmicCensorship
