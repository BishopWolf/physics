import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime
import Definitions.Def_wcc_connD
import Definitions.Def_wcc_Wmat
open Set Filter Topology StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem riemann_pullback_eq_connD_values {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)
              + (∑ F : Fin 4,
                  Wmat g ι c x E F *
                    (connD g ι d b F x -
                      pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by sorry

end WeakCosmicCensorship
