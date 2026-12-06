import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

theorem solution  (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x = - riemann g a b d c x := by
  simp only [riemann]
  ring
