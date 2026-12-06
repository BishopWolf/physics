/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.ChartCalculus
public import Gravitation.WeakCosmicCensorship.MetricCompatibility
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# The ambient metric along a slice

The chart derivative along an embedded slice of the ambient metric, written with the ambient
Christoffel symbol.  This is the base of the Gauss-formula chain: the Gauss and Codazzi equations
differentiate the metric on the slice, and this is the metric-compatibility identity that turns
those derivatives into ambient connection coefficients.

## i. Overview

The four-dimensional metric-compatibility lemma `pd_metric_eq_christoffel` is stated with symmetry
of the metric as a global hypothesis.  A spacetime metric is symmetric only on the open region `U`
where it is Lorentzian, so the first step is a local version whose symmetry hypothesis is confined
to `U`.  Composing it with the chain rule along the embedding gives the slice form.

## ii. Key results

- `metric_symm` — A spacetime metric is symmetric at every point of its chart
- `pd3_jac34_comm` — The mixed slice derivatives of the Jacobian agree
- `connD_symm` — The covariant derivative of the Jacobian is symmetric in its slice pair
- `christoffel_symm_slice` — The Christoffel symbol is symmetric in its lower pair on the region
- `pd_metric_eq_christoffel_local` — Metric compatibility at a point of the spacetime region
- `pd3_metric_eq_christoffel` — The same identity along an embedded slice

## iii. Table of contents

- A. Symmetry on the spacetime region
- B. Metric compatibility along the slice

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
-/

@[expose] public section

open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix

namespace WeakCosmicCensorship

/-! ## A. Symmetry on the spacetime region -/

/-- A Lorentzian matrix is symmetric, being congruent to the symmetric Minkowski matrix. -/
lemma isLorentzianMatrix_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    Matrix.transpose A = A := by
  obtain ⟨P, -, rfl⟩ := h
  have hm : Matrix.transpose minkowskiMatrix = minkowskiMatrix := by
    simp [minkowskiMatrix, Matrix.diagonal_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hm, Matrix.mul_assoc]

/-- The metric of a spacetime is symmetric at each point of its chart. -/
lemma metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by
  have h := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have hab : Matrix.transpose (g x) a b = g x a b := by rw [h]
  simpa [Matrix.transpose_apply] using hab.symm

/-- The mixed chart derivatives of the Jacobian columns of a `C^2` embedding agree. -/
lemma pd3_jac34_comm (a b : Fin 3) (ι : Coords3 → Coords) (A : Fin 4) (x : Coords3)
    (hι : ContDiffAt ℝ 2 ι x) :
    pd3 a (fun y => jac34 ι y A b) x = pd3 b (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp : ContDiffAt ℝ 2 ((fun v : Coords => v A) ∘ ι) x := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  exact pd3_pd3_comm a b (fun z => ι z A) x hf

/-- The chart Christoffel symbol of a spacetime is symmetric in its lower pair at every point
of the spacetime region. -/
lemma christoffel_symm_slice {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    christoffel g a b c x = christoffel g a c b x := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have e : ∀ p q : Fin 4, (fun y => g y p q) =ᶠ[𝓝 x] (fun y => g y q p) :=
    fun p q => Filter.eventually_of_mem hU fun y hy => metric_symm hs hy p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr_nhds b _ _ x (e d c), pd_congr_nhds c _ _ x (e b d),
    pd_congr_nhds d _ _ x (e b c)]
  ring

/-- The covariant derivative of the Jacobian is symmetric in the two slice directions. -/
lemma connD_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by
  simp only [connD]
  rw [pd3_jac34_comm a b ι A x hι]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [christoffel_symm_slice hs hx A D C]
  ring

/-- A Lorentzian matrix is invertible. -/
lemma isLorentzianMatrix_isUnit_det {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    IsUnit A.det := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : (Matrix.transpose P * minkowskiMatrix * P).det
      = P.det * P.det * minkowskiMatrix.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hm : minkowskiMatrix.det ≠ 0 := by
    rw [minkowskiMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    rintro i -
    by_cases h : i = 0 <;> simp [h]
  rw [hd]
  exact (hP.mul hP).mul (isUnit_iff_ne_zero.2 hm)

/-! ## B. Metric compatibility along the slice -/

/-- Metric compatibility of the four-dimensional chart connection at a point of an open
spacetime region, with symmetry only where the metric is a spacetime metric. -/
lemma pd_metric_eq_christoffel_local {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    refine pd_congr_nhds a _ _ x ?_
    filter_upwards [hU] with z hz
    exact metric_symm hs hz c b
  have hdet : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b :=
    Finset.sum_congr rfl fun e _ => by rw [metric_symm hs hx b e]
  rw [sum_christoffel_mul_metric hdet (fun p q => metric_symm hs hx p q) a b c, h2,
    sum_christoffel_mul_metric hdet (fun p q => metric_symm hs hx p q) a c b, hbc]
  ring

/-- The chart derivative along the slice of the ambient metric, written with the ambient
Christoffel symbol. -/
lemma pd3_metric_eq_christoffel {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x)
    (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by
  have hdiff : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  rw [pd3_comp (φ := fun z => g z a b) (ι := ι) (hφ := hdiff a b) (hι := hι)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd_metric_eq_christoffel_local hs hx E a b]

end WeakCosmicCensorship
