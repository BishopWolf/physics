import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The algebraic Bianchi identity for the lowered Riemann tensor. -/
theorem solution (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x + riemannLower g a c d b x + riemannLower g a d b c x = 0 := by
  have bianchi : ∀ a b c d : Fin 4,
      riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by
    intro a b c d
    have p1 : pd c (fun y => christoffel g a d b y) x
        = pd c (fun y => christoffel g a b d y) x := by
      congr 1
      funext y
      exact hΓ y a d b
    have p2 : pd d (fun y => christoffel g a c b y) x
        = pd d (fun y => christoffel g a b c y) x := by
      congr 1
      funext y
      exact hΓ y a c b
    have p3 : pd b (fun y => christoffel g a d c y) x
        = pd b (fun y => christoffel g a c d y) x := by
      congr 1
      funext y
      exact hΓ y a d c
    have e1 : (∑ e : Fin 4, christoffel g a c e x * christoffel g e d b x)
        = ∑ e : Fin 4, christoffel g a c e x * christoffel g e b d x :=
      Finset.sum_congr rfl fun e _ => by rw [hΓ x e d b]
    have e2 : (∑ e : Fin 4, christoffel g a d e x * christoffel g e c b x)
        = ∑ e : Fin 4, christoffel g a d e x * christoffel g e b c x :=
      Finset.sum_congr rfl fun e _ => by rw [hΓ x e c b]
    have e3 : (∑ e : Fin 4, christoffel g a b e x * christoffel g e d c x)
        = ∑ e : Fin 4, christoffel g a b e x * christoffel g e c d x :=
      Finset.sum_congr rfl fun e _ => by rw [hΓ x e d c]
    simp only [riemann, p1, p2, p3, e1, e2, e3]
    ring
  simp only [riemannLower, Fin.sum_univ_four]
  have h0 := bianchi 0 b c d
  have h1 := bianchi 1 b c d
  have h2 := bianchi 2 b c d
  have h3 := bianchi 3 b c d
  linear_combination (g x a 0) * h0 + (g x a 1) * h1 + (g x a 2) * h2 + (g x a 3) * h3

end WeakCosmicCensorship
