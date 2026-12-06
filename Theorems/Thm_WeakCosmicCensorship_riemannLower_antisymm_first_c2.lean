import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The lowered Riemann tensor is antisymmetric in its first pair, for a metric that is symmetric
as a function of the point, twice differentiable there, with the inverse metric inverting it
everywhere and Christoffel symbols differentiable at the point. -/
theorem riemannLower_antisymm_first_c2 (g : MetricField) (x : Coords)
    (hsym : ∀ y : Coords, ∀ a b : Fin 4, g y a b = g y b a)
    (hinv : ∀ y : Coords, ∀ m j : Fin 4,
      ∑ a : Fin 4, ginv g y a m * g y a j = if m = j then 1 else 0)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x)
    (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 :=
  sorry
end WeakCosmicCensorship
