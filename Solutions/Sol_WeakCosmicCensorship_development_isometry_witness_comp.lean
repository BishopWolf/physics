import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set Filter Topology StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The four-dimensional chain rule for the chart derivative. -/
lemma pd_comp (a : Fin 4) (φ : Coords → ℝ) (F : Coords → Coords) (x : Coords)
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pd a (fun y => φ (F y)) x = ∑ A : Fin 4, pd A φ (F x) * jac F x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (F y)) = φ ∘ F := rfl
  have hderiv : HasFDerivAt (φ ∘ F) ((fderiv ℝ φ (F x)).comp (fderiv ℝ F x)) x :=
    hφ.hasFDerivAt.comp x hF.hasFDerivAt
  have h1 : pd a (fun y => φ (F y)) x
      = fderiv ℝ φ (F x) (fderiv ℝ F x (dir a)) := by
    rw [hfun]
    simp only [pd, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (F x) v = ∑ A : Fin 4, v A * pd A φ (F x) := by
    intro v
    show (fderiv ℝ φ (F x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (F x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ F x (dir a)) A = jac F x A a from by
    simp [jac, pd, fderiv_apply hF A]]
  ring

/-- The Jacobian of a composition is the product of the Jacobians. -/
lemma jac_comp (F G : Coords → Coords) (x : Coords)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jac (F ∘ G) x = jac F (G x) * jac G x := by
  ext a b
  simp only [jac, Matrix.of_apply, Matrix.mul_apply, Function.comp_apply]
  have hFcoord : DifferentiableAt ℝ (fun y => F y a) (G x) :=
    (differentiableAt_apply (𝕜 := ℝ) (i := a) (f := F (G x))).comp (G x) hF
  rw [pd_comp b (fun y => F y a) G x hFcoord hG]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [jac]

/-- Isometry witnesses of developments compose. -/
theorem _root_.solution {h k : Field3} {D D' D'' : Development h k}
    {F G : Coords → Coords}
    (hFmap : MapsTo F D'.U D.U) (hFinj : InjOn F D'.U)
    (hFsmooth : ContDiffOn ℝ (⊤ : ℕ∞) F D'.U)
    (hFmetric : ∀ x ∈ D'.U, ∀ v w : Coords,
      gip D'.g x v w = gip D.g (F x) ((jac F x).mulVec v) ((jac F x).mulVec w))
    (hFslice : ∀ x : Coords3, F (D'.ι x) = D.ι x)
    (hGmap : MapsTo G D''.U D'.U) (hGinj : InjOn G D''.U)
    (hGsmooth : ContDiffOn ℝ (⊤ : ℕ∞) G D''.U)
    (hGmetric : ∀ x ∈ D''.U, ∀ v w : Coords,
      gip D''.g x v w = gip D'.g (G x) ((jac G x).mulVec v) ((jac G x).mulVec w))
    (hGslice : ∀ x : Coords3, G (D''.ι x) = D'.ι x) :
    ∃ H : Coords → Coords,
      MapsTo H D''.U D.U ∧ InjOn H D''.U ∧ ContDiffOn ℝ (⊤ : ℕ∞) H D''.U ∧
      (∀ x ∈ D''.U, ∀ v w : Coords,
        gip D''.g x v w = gip D.g (H x) ((jac H x).mulVec v) ((jac H x).mulVec w)) ∧
      (∀ x : Coords3, H (D''.ι x) = D.ι x) := by
  refine ⟨F ∘ G, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hFmap (hGmap hx)
  · intro x hx y hy hxy
    apply hGinj hx hy
    apply hFinj (hGmap hx) (hGmap hy)
    simpa [Function.comp_apply] using hxy
  · exact hFsmooth.comp hGsmooth hGmap
  · intro x hx v w
    have hx' : G x ∈ D'.U := hGmap hx
    have hFdiff : DifferentiableAt ℝ F (G x) :=
      (hFsmooth.contDiffAt (D'.spacetime.isOpen.mem_nhds hx')).differentiableAt (by simp)
    have hGdiff : DifferentiableAt ℝ G x :=
      (hGsmooth.contDiffAt (D''.spacetime.isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [hGmetric x hx v w, hFmetric (G x) hx' ((jac G x).mulVec v) ((jac G x).mulVec w)]
    rw [jac_comp F G x hFdiff hGdiff]
    simp only [Function.comp_apply, Matrix.mulVec_mulVec]
  · intro x
    simp only [Function.comp_apply, hGslice x, hFslice x]

end WeakCosmicCensorship
