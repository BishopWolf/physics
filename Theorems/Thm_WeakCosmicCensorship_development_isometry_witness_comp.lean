import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- Isometry witnesses of developments compose. -/
theorem development_isometry_witness_comp {h k : Field3} {D D' D'' : Development h k}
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
  sorry

end WeakCosmicCensorship
