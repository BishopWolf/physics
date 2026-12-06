import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The second chart derivative of the metric, in component form: differentiating metric
compatibility once more with the product rule. -/
theorem pd_pd_g_expansion (g : MetricField) (x : Coords) (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (α σ p q : Fin 4) :
    pd p (fun y => pd q (fun z => g z α σ) y) x =
      (∑ β, pd p (christoffel g β q α) x * g x β σ)
        + (∑ β, pd p (christoffel g β q σ) x * g x α β)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p β x * g x γ σ)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p σ x * g x β γ)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p α x * g x γ β)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p β x * g x α γ) :=
  sorry
end WeakCosmicCensorship
