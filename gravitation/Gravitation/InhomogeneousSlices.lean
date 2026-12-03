/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Gravitation.SobolevInitialData

/-!

# Conformally flat inhomogeneous slices

## i. Overview

Every constraint solution so far is spatially homogeneous: the isotropic slices are a
conformal factor times the identity, the Milne slice and the curved FLRW slices depend on
the radius through `s = 1 + k|x|²/4`, and the Kasner data are constant.  The first data in
this development that depend on the position are the conformally flat ones recorded here.

On the chart the conformal factor `s = 1 + x₀` multiplies the flat metric with its fourth
power, `h_{ij} = s^4 δ_{ij}`.  The slice is genuinely curved: its Ricci tensor is
`⁴diag(1, -1/2, -1/2)/s²` up to the factor `4`, so it does not vanish, yet its scalar
curvature does, `³R = 0`.  Taking the extrinsic curvature to vanish therefore gives vacuum
constraint data: the momentum constraint is trivial and the Hamiltonian value is `³R = 0`.
These are data at a moment of time symmetry whose spatial geometry is not flat, which is
exactly the shape of input the theorem consumes.

## ii. Key results

- `planarSpatialMetric`, `planarSpatialMetricInv` : the slice `h_{ij} = (1 + x₀)^4 δ_{ij}`
  and its inverse.
- `christoffel_planar` : its Christoffel symbols are `(2/s) A^l_{ij}` with
  `A^l_{ij} = δ^l_i δ_{j0} + δ^l_j δ_{i0} - δ_{ij} δ^l_0`.
- `ricciTensor_planar` : `³Ric_{ij} = diag(4, -2, -2)_{ij}/s²`.
- `spatialScalarCurvOf_planar` : `³R = 0`.
- `ricciTensor_planar_ne_zero` : the slice is not flat.
- `planar_data_constraints` : with vanishing extrinsic curvature the data solve both ADM
  constraints.

## iii. Table of contents

- A. The planar conformal slice
- B. Curvature of the slice
- C. Vacuum constraint data

## iv. References

* E. Gourgoulhon, *3+1 Formalism in General Relativity: Bases of Numerical Relativity*,
  Lecture Notes in Physics 846, Springer (2012), Ch. 3. [ref: Gourgoulhon2012, Ch. 3]
* R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Ch. 10.

-/

@[expose] public section

namespace GeneralRelativity.InitialData

open GeneralRelativity.CoordinateCurvature GeneralRelativity.Metrics GeneralRelativity.Tensors

/-!
## A. The planar conformal slice
-/

/-- The planar conformal factor `s = 1 + x₀`, which vanishes on the plane `x₀ = -1`. -/
noncomputable def planarS (x : SpaceChart) : ℝ := 1 + x 0

/-- The spatially inhomogeneous planar slice `h_{ij} = (1 + x₀)^4 δ_{ij}`. -/
noncomputable def planarSpatialMetric (x : SpaceChart) : Tensor2 3 :=
  fun i j => if i = j then planarS x ^ 4 else 0

/-- The inverse of the planar slice, `h^{ij} = (1 + x₀)^{-4} δ^{ij}`. -/
noncomputable def planarSpatialMetricInv (x : SpaceChart) : Tensor2 3 :=
  fun i j => if i = j then (planarS x ^ 4)⁻¹ else 0

/-- The conformal factor along a coordinate line: `s` depends only on the first coordinate. -/
lemma planarS_update (t : Fin 3) (x : SpaceChart) (u : ℝ) :
    planarS (Function.update x t u) = 1 + (if t = 0 then u else x 0) := by
  by_cases h : t = 0
  · subst h
    simp [planarS]
  · have h0 : ¬ (0 = t) := fun hh => h hh.symm
    simp [planarS, h, h0]

/-- The derivative of the conformal factor along a coordinate line. -/
lemma hasDerivAt_planarS_slice (t : Fin 3) (x : SpaceChart) :
    HasDerivAt (fun u : ℝ => planarS (Function.update x t u)) (if t = 0 then 1 else 0) (x t) := by
  have hfun : (fun u : ℝ => planarS (Function.update x t u))
      = fun u => 1 + (if t = 0 then u else x 0) := by
    funext u
    exact planarS_update t x u
  rw [hfun]
  split_ifs with h
  · subst h
    simpa [add_comm] using (hasDerivAt_id (x 0)).const_add (1 : ℝ)
  · simpa using hasDerivAt_const (x := x t) (c := 1 + x 0)

/-- The coordinate derivative of the conformal factor. -/
lemma coordDeriv_planarS (t : Fin 3) (x : SpaceChart) :
    CoordinateCurvature.coordDeriv t (fun y => planarS y) x = if t = 0 then 1 else 0 :=
  CoordinateCurvature.coordDeriv_of_hasDerivAt t (hasDerivAt_planarS_slice t x)

/-- The coordinate derivative of `s²`. -/
lemma coordDeriv_planarS_sq (m : Fin 3) (x : SpaceChart) :
    CoordinateCurvature.coordDeriv m (fun y => planarS y * planarS y) x =
      2 * planarS x * (if m = 0 then 1 else 0) := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => planarS (Function.update x m s)) (x m) :=
    (hasDerivAt_planarS_slice m x).differentiableAt
  rw [CoordinateCurvature.coordDeriv_mul m x hd hd, coordDeriv_planarS]
  ring

/-- The coordinate derivative of `s⁴`, which is `4 s³` in the first direction only. -/
lemma coordDeriv_planarS_pow4 (m : Fin 3) (x : SpaceChart) :
    CoordinateCurvature.coordDeriv m (fun y => planarS y ^ 4) x =
      4 * planarS x ^ 3 * (if m = 0 then 1 else 0) := by
  have hfun : (fun y => planarS y ^ 4)
      = fun y => (planarS y * planarS y) * (planarS y * planarS y) := by
    funext y
    ring
  rw [hfun]
  have h1 : DifferentiableAt ℝ (fun s : ℝ => planarS (Function.update x m s)) (x m) :=
    (hasDerivAt_planarS_slice m x).differentiableAt
  have hd : DifferentiableAt ℝ
      (fun s : ℝ => planarS (Function.update x m s) * planarS (Function.update x m s)) (x m) :=
    h1.mul h1
  rw [CoordinateCurvature.coordDeriv_mul m x hd hd, coordDeriv_planarS_sq]
  ring

/-- The coordinate derivative of one component of the planar slice. -/
lemma coordDeriv_planarSpatialMetric (m i j : Fin 3) (x : SpaceChart) :
    CoordinateCurvature.coordDeriv m (fun y => planarSpatialMetric y i j) x =
      (if i = j then 1 else 0) * (4 * planarS x ^ 3 * (if m = 0 then 1 else 0)) := by
  have hfun : (fun y => planarSpatialMetric y i j)
      = fun y => planarS y ^ 4 * (if i = j then 1 else 0) := by
    funext y
    by_cases hij : i = j <;> simp [planarSpatialMetric, hij]
  rw [hfun, coordDeriv_mul_const, coordDeriv_planarS_pow4]
  ring

/-- The index pattern `A^l_{ij} = δ^l_i δ_{j0} + δ^l_j δ_{i0} - δ_{ij} δ^l_0` of the
planar Christoffel symbols. -/
noncomputable def planarA (l i j : Fin 3) : ℝ :=
  (if l = i then (if j = 0 then 1 else 0) else 0)
    + (if l = j then (if i = 0 then 1 else 0) else 0)
    - (if i = j then (if l = 0 then 1 else 0) else 0)

/-- Closed-form Christoffel symbols `Γ^l_{ij} = (2/s) A^l_{ij}` of the planar slice. -/
noncomputable def planarChristoffel (x : SpaceChart) (l i j : Fin 3) : ℝ :=
  (2 / planarS x) * planarA l i j

/-- **Christoffel symbols of the planar slice.** -/
lemma christoffel_planar (x : SpaceChart) (hs : planarS x ≠ 0) (l i j : Fin 3) :
    GeneralRelativity.Metrics.christoffel planarSpatialMetric planarSpatialMetricInv x l i j =
      planarChristoffel x l i j := by
  have hdiag : ∀ l' : Fin 3, l' ≠ l → planarSpatialMetricInv x l l' = 0 := by
    intro l' hl'
    simp [planarSpatialMetricInv, Ne.symm hl']
  rw [GeneralRelativity.Metrics.christoffel_diag _ _ x l i j hdiag]
  rw [coordDeriv_planarSpatialMetric i j l x, coordDeriv_planarSpatialMetric j i l x,
    coordDeriv_planarSpatialMetric l i j x]
  simp only [planarSpatialMetricInv]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [planarChristoffel, planarA] <;> field_simp [hs] <;> ring

/-!
## B. Curvature of the slice
-/

/-- The derivative of the inverse conformal factor `s^{-1}`. -/
lemma coordDeriv_planarS_inv (t : Fin 3) (x : SpaceChart) (hs : planarS x ≠ 0) :
    CoordinateCurvature.coordDeriv t (fun y => (planarS y)⁻¹) x =
      -((if t = 0 then 1 else 0) * planarS x ^ 2)⁻¹ := by
  refine CoordinateCurvature.coordDeriv_of_hasDerivAt t ?_
  have hs' : planarS (Function.update x t (x t)) ≠ 0 := by
    rwa [Function.update_eq_self]
  have h := (hasDerivAt_planarS_slice t x).inv hs'
  rw [Function.update_eq_self] at h
  convert h using 1
  by_cases h0 : t = 0 <;> simp [h0, div_eq_mul_inv]

/-- The coordinate derivative of the planar Christoffel field. -/
lemma coordDeriv_planarChristoffel (t l i j : Fin 3) (x : SpaceChart) (hs : planarS x ≠ 0) :
    CoordinateCurvature.coordDeriv t (fun y => planarChristoffel y l i j) x =
      -(2 * (if t = 0 then 1 else 0) * planarA l i j) * (planarS x ^ 2)⁻¹ := by
  have hfun : (fun y => planarChristoffel y l i j)
      = fun y => (planarS y)⁻¹ * (2 * planarA l i j) := by
    funext y
    simp only [planarChristoffel]
    ring
  rw [hfun, coordDeriv_mul_const, coordDeriv_planarS_inv t x hs]
  by_cases h : t = 0
  · simp [h, mul_comm]
  · simp [h]

/-- **The Ricci tensor of the planar slice is `diag(4, -2, -2)/s²`.**  The slice is
inhomogeneous: its Ricci tensor does not vanish, even though its scalar curvature does. -/
lemma ricciTensor_planar (x : SpaceChart) (hs : planarS x ≠ 0) (i j : Fin 3) :
    GeneralRelativity.Tensors.Ricci.ricciTensor planarSpatialMetric planarSpatialMetricInv x i j =
      if i = j then (if i = 0 then 4 else -2) / planarS x ^ 2 else 0 := by
  have hne : ∀ᶠ y in nhds x, planarS y ≠ 0 := by
    have hcont : Continuous (fun y : SpaceChart => planarS y) := by
      unfold planarS
      fun_prop
    exact (isOpen_ne.preimage hcont).mem_nhds hs
  have hdG : ∀ (μ ρ σ ν : Fin 3),
      CoordinateCurvature.coordDeriv μ (fun y => GeneralRelativity.Metrics.christoffel
        planarSpatialMetric planarSpatialMetricInv y ρ σ ν) x =
        -(2 * (if μ = 0 then 1 else 0) * planarA ρ σ ν) * (planarS x ^ 2)⁻¹ := by
    intro μ ρ σ ν
    rw [CoordinateCurvature.coordDeriv_congr_nhds μ x
      (hne.mono (fun y hy => christoffel_planar y hy ρ σ ν))]
    exact coordDeriv_planarChristoffel μ ρ σ ν x (hs)
  have hG : ∀ (l i j : Fin 3),
      GeneralRelativity.Metrics.christoffel planarSpatialMetric planarSpatialMetricInv x l i j =
        planarChristoffel x l i j := fun l i j => christoffel_planar x hs l i j
  simp only [GeneralRelativity.Tensors.Ricci.ricciTensor,
    GeneralRelativity.Tensors.Riemann.riemann, Fin.sum_univ_three, hdG, hG,
    planarChristoffel, planarA]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs] <;> ring

/-- **The planar slice has vanishing scalar curvature**, `³R = 0`, while its Ricci tensor
does not vanish. -/
lemma spatialScalarCurvOf_planar (x : SpaceChart) (hs : planarS x ≠ 0) :
    spatialScalarCurvOf planarSpatialMetric planarSpatialMetricInv x = 0 := by
  have h : ∀ i j : Fin 3,
      GeneralRelativity.Tensors.Ricci.ricciTensor planarSpatialMetric planarSpatialMetricInv x i j =
        if i = j then (if i = 0 then 4 else -2) / planarS x ^ 2 else 0 :=
    fun i j => ricciTensor_planar x hs i j
  simp only [spatialScalarCurvOf, GeneralRelativity.Tensors.Ricci.ricciScalar,
    Fin.sum_univ_three, h]
  simp [planarSpatialMetricInv]
  field_simp [hs]
  ring

/-- The planar slice is not flat: the first Ricci component is `4/s²`. -/
lemma ricciTensor_planar_ne_zero (x : SpaceChart) (hs : planarS x ≠ 0) :
    GeneralRelativity.Tensors.Ricci.ricciTensor planarSpatialMetric planarSpatialMetricInv x 0 0
      ≠ 0 := by
  rw [ricciTensor_planar x hs]
  have h4 : (4 : ℝ) / planarS x ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  simpa using h4

/-!
## C. Vacuum constraint data
-/

/-- **The planar slice is vacuum constraint data at a moment of time symmetry.**  With
vanishing extrinsic curvature the momentum constraint is trivial, and the Hamiltonian
value is the scalar curvature `³R = 0`. -/
lemma planar_data_constraints (x : SpaceChart) (hs : planarS x ≠ 0) :
    hamiltonianConstraintOf planarSpatialMetric planarSpatialMetricInv
        (fun _ => (0 : Tensor2 3)) x = 0 ∧
      ∀ i : Fin 3,
        momentumConstraintOf planarSpatialMetricInv (fun _ => (0 : Tensor2 3)) x i = 0 := by
  constructor
  · simp only [hamiltonianConstraintOf, spatialScalarCurvOf_planar x hs]
    simp
  · intro i
    simp [momentumConstraintOf, CoordinateCurvature.coordDeriv_const]

end GeneralRelativity.InitialData
