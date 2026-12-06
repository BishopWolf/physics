import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data
import Definitions.Def_wcc_spacetime

open Set StrongCosmicCensorship
open Filter Topology

namespace WeakCosmicCensorship

/-- Mixed chart partial derivatives of a `C^2` scalar field on the slice commute. -/
theorem _root_.solution (a b : Fin 3) (f : Coords3 → ℝ) (x : Coords3)
    (hf : ContDiffAt ℝ 2 f x) :
    pd3 a (fun y => pd3 b f y) x = pd3 b (fun y => pd3 a f y) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 a) x)
  simp only [pd3, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir3 a) (dir3 b)

end WeakCosmicCensorship
