import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
import Definitions.Def_WCC_SmoothDevelopment

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- Every smooth development is a development with the same geometric data. -/
theorem _root_.solution {h k : Field3} (D : SmoothDevelopment h k) :
    ∃ D' : Development h k, D'.U = D.U ∧ D'.g = D.g ∧ D'.ι = D.ι ∧ D'.T = D.T :=
  ⟨⟨D.U, D.g, D.T, D.ι, D.spacetime, D.vacuum, D.timeOrient, D.ι_smooth, D.ι_inj,
    D.ι_immersion, D.ι_maps, D.cauchy, ⟨D.n, D.n_unit, D.n_orth, D.h_eq, D.k_eq⟩⟩,
   rfl, rfl, rfl, rfl⟩

end WeakCosmicCensorship
