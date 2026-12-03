/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.Bianchi
public import Gravitation.InitialDataInterface
public import Gravitation.ReducedWave3D
public import Gravitation.WaveEnergy
public import Gravitation.WaveEnergy3D
public import Gravitation.Relativity.General.Schwarzschild.Basic
public import Gravitation.Relativity.General.SchwarzschildDeSitter.Basic
public import Gravitation.Relativity.Metrics.CoordinateMetric
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Sobolev H¹ norms, embedding/trace estimates, and nonlinear constraint solutions

## i. Overview

The Cauchy problem for the Einstein equations asks for a spacetime whose data on
a spacelike slice reproduce a prescribed spatial metric, extrinsic curvature and
matter content, and whose evolution satisfies the field equations.  The
existence and uniqueness theory for that problem is posed in Sobolev spaces: the
hyperbolic reduction is solved in `H^s`, and the energy estimates behind it need
a norm that controls a field together with its first spatial derivatives on a
bounded box.  This module supplies the parts of that picture formalised here:

* 1D and 3D-box Sobolev `H¹` energy norms (`sobolevH1NormSq1D`, `sobolevH1NormSq3D`)
  with nonnegativity and component dominance inequalities;
* the 1D Sobolev embedding `H¹([0, L]) ↪ L^∞([0, L])` (`sobolev_embedding_1D`),
  proved from the Fundamental Theorem of Calculus and Cauchy–Schwarz;
* the 1D boundary trace estimate (`trace_estimate_1D`);
* derived 3D geometric curvature (`spatialRiemannOf`, `spatialRicciOf`,
  `spatialScalarCurvOf`) and ADM constraints (`hamiltonianConstraintOf`,
  `momentumConstraintOf`) computed directly from a 3-metric field `(h, hinv)`
  and extrinsic curvature field `K`, without supplying `R3` or `dK` by hand;
* three constraint solutions: the Brill–Lindquist / Lichnerowicz harmonic
  conformal factor (`spatialLaplacian3D_brillLindquistPhi`), the curved 3D
  Schwarzschild–de Sitter spatial slice (`spatialScalarCurvOf_sdsSpatial = 2 Λ`,
  vacuum at `Λ = 0` with nonzero spatial Ricci curvature), and flat FLRW initial
  data (`flrw_initial_constraints`); together with the full computation of the
  spatial scalar curvature of an isotropic slicing of curvature `k`,
  `³R = 6k/a²` (`spatialScalarCurvOf_flrwIsotropic`), which turns the curved
  FLRW data into a solved constraint system (`flrwCurved_constraints`).  The Brill–Lindquist conformal factor is
  [ref: BrillLindquist1963] and the ADM form of the constraints is
  [ref: Gourgoulhon2012, Ch. 4].

## ii. Key results

- `sobolevH1NormSq1D` : the squared `H¹` energy `∫₀^L (u² + u'²)` of a field on an
  interval, with nonnegativity and the two dominance inequalities
  `l2_le_sobolevH1_1D` and `deriv_l2_le_sobolevH1_1D`.
- `sobolev_embedding_1D` : the `H¹([0, L]) → L^∞([0, L])` bound, proved from the
  Fundamental Theorem of Calculus and Cauchy–Schwarz.
- `trace_estimate_1D` : the boundary trace of a field is controlled by its `H¹`
  energy.
- `sobolevH1NormSq3D` : the same energy on a closed 3D box, which bounds the `L²`
  and gradient integrals separately (`l2_le_sobolevH1_3D`,
  `grad_le_sobolevH1_3D`).
- `spatialLaplacian3D_brillLindquistPhi`, `spatialScalarCurvOf_sdsSpatial`,
  `flrw_initial_constraints` : the Brill–Lindquist conformal factor, the
  Schwarzschild–de Sitter spatial slice and flat FLRW data solve the ADM
  constraint operators of Section C.
- `spatialScalarCurvOf_flrwIsotropic` : the scalar curvature of the isotropic
  conformal slice is `6k/a²`, obtained from its Christoffel symbols and Ricci
  tensor; `flrwCurved_constraints` then solves both ADM constraints for curved
  FLRW data under `3 ((a')² + k) = Λ a²`.

## iii. Table of contents

- A. 1D Sobolev H¹ norm, Sobolev embedding, and trace estimate
- B. 3D-box Sobolev H¹ norm
- C. Derived 3D spatial curvature and ADM constraint operators
- D. Solving the nonlinear constraints

## iv. References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §5.6. [ref: Evans2010PDE]
* D. R. Brill, R. W. Lindquist, *Interaction Energy in Geometrostatics*, Phys. Rev. 131,
  pp. 471–476 (1963). [ref: BrillLindquist1963]
* E. Gourgoulhon, *3+1 Formalism in General Relativity: Bases of Numerical Relativity*,
  Lecture Notes in Physics 846, Springer (2012), Ch. 4
  (https://arxiv.org/pdf/gr-qc/0703035#page=60). [ref: Gourgoulhon2012, Ch. 4]
-/
@[expose] public section

open GeneralRelativity.Tensors.Riemann GeneralRelativity.Tensors.Ricci GeneralRelativity.Tensors
    GeneralRelativity.Metrics

open GeneralRelativity

namespace GeneralRelativity.InitialData

open MeasureTheory Filter Topology
open scoped Interval

/-- Schwarzschild spacetime of mass `M`, named so lapse expressions read as
`(schwarzschildSpacetime M).metricFn r`. -/
abbrev schwarzschildSpacetime (M : ℝ) : Schwarzschild.SchwarzschildSpacetime :=
  ⟨M⟩

/-- Schwarzschild–de Sitter spacetime of mass `M` and cosmological constant
`Λ`, named so lapse expressions read as `(sdsSpacetime M Λ).metricFn r`. -/
abbrev sdsSpacetime (M Λ : ℝ) : SchwarzschildDeSitter.SchwarzschildDeSitterSpacetime :=
  ⟨M, Λ⟩

/-! ## A. 1D Sobolev H¹ norm, Sobolev embedding, and trace estimate -/

/-- Squared `H¹([a, b])` Sobolev norm `∫ u² + ∫ (u')²`. -/
noncomputable def sobolevH1NormSq1D (u u' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ x in a..b, u x ^ 2) + (∫ x in a..b, u' x ^ 2)

lemma sobolevH1NormSq1D_nonneg (u u' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ sobolevH1NormSq1D u u' a b := by
  rw [sobolevH1NormSq1D]
  exact add_nonneg
    (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)
    (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)

lemma l2_le_sobolevH1_1D (u u' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, u x ^ 2) ≤ sobolevH1NormSq1D u u' a b := by
  rw [sobolevH1NormSq1D]
  have h := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun x => u' x ^ 2)
    fun _ _ => sq_nonneg _
  linarith

lemma deriv_l2_le_sobolevH1_1D (u u' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, u' x ^ 2) ≤ sobolevH1NormSq1D u u' a b := by
  rw [sobolevH1NormSq1D]
  have h := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun x => u x ^ 2)
    fun _ _ => sq_nonneg _
  linarith

/-- Normalisation of the quadratic form `C t² - 2 B t + x` at its minimiser `t = B / C`:
multiplying by `C ≠ 0` clears the denominator and yields `C x - B²`. -/
private lemma quadratic_form_mul {B C x : ℝ} (hC : C ≠ 0) :
    C * (C * (B / C) ^ 2 - 2 * B * (B / C) + x) = C * x - B ^ 2 := by
  field_simp [hC]
  ring

/-- Cauchy–Schwarz inequality on `[0, x]`: `(∫₀ˣ f)² ≤ x ∫₀ˣ f²`. -/
lemma sq_intervalIntegral_le (f : ℝ → ℝ) (hf : Continuous f) {x : ℝ} (hx : 0 ≤ x) :
    (∫ s in (0 : ℝ)..x, f s) ^ 2 ≤ x * ∫ s in (0 : ℝ)..x, f s ^ 2 := by
  let B : ℝ := ∫ s in (0 : ℝ)..x, f s
  let C : ℝ := ∫ s in (0 : ℝ)..x, f s ^ 2
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hx fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ C * t ^ 2 - 2 * B * t + x := by
    intro t
    have hi : 0 ≤ ∫ s in (0 : ℝ)..x, (t * f s - 1) ^ 2 :=
      intervalIntegral.integral_nonneg hx fun _ _ => sq_nonneg _
    have hexp : (fun s : ℝ => (t * f s - 1) ^ 2) =
        fun s : ℝ => t ^ 2 * f s ^ 2 + (-(2 * t) * f s + 1) := by
      funext s
      ring
    have int1 : IntervalIntegrable (fun s : ℝ => t ^ 2 * f s ^ 2) volume 0 x :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable 0 x
    have int2 : IntervalIntegrable (fun s : ℝ => -(2 * t) * f s) volume 0 x :=
      (continuous_const.mul hf).intervalIntegrable 0 x
    have int3 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x :=
      continuous_const.intervalIntegrable 0 x
    rw [hexp, intervalIntegral.integral_add int1 (int2.add int3),
      intervalIntegral.integral_add int2 int3,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at hi
    simp only [smul_eq_mul, sub_zero] at hi
    change 0 ≤ t ^ 2 * C + (-(2 * t) * B + x * 1) at hi
    linarith
  by_cases hC0 : C = 0
  · by_cases hB0 : B = 0
    · simp [B, hB0, C, hC0]
    · have hbad := hquad ((x + 1) / (2 * B))
      dsimp only [C, B] at hbad ⊢
      simp only [C] at hC0
      rw [hC0, zero_mul, zero_sub] at hbad
      have hsimp : 2 * (∫ s in (0 : ℝ)..x, f s) * ((x + 1) / (2 * (∫ s in (0 : ℝ)..x, f s))) =
          x + 1 := by
        change (∫ s in (0 : ℝ)..x, f s) ≠ 0 at hB0
        field_simp [hB0]
      linarith
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hmin := hquad (B / C)
    have hmul : 0 ≤ C * (C * (B / C) ^ 2 - 2 * B * (B / C) + x) :=
      mul_nonneg hC hmin
    have halg : C * (C * (B / C) ^ 2 - 2 * B * (B / C) + x) = C * x - B ^ 2 :=
      quadratic_form_mul hC0
    rw [halg] at hmul
    change B ^ 2 ≤ x * C
    linarith

/-- **1D Sobolev embedding `H¹([0, L]) ↪ L^∞([0, L])`**:
if `u 0 = 0`, then `u(x)² ≤ L ∫₀ᴸ (u')²` for every `x ∈ [0, L]`. -/
lemma sobolev_embedding_1D (u u' : ℝ → ℝ)
    (hderiv : ∀ s, HasDerivAt u (u' s) s) (hu' : Continuous u')
    (hu0 : u 0 = 0) {x L : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    u x ^ 2 ≤ L * ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
  have hint_x : IntervalIntegrable u' volume 0 x := hu'.intervalIntegrable 0 x
  have hftc : (∫ s in (0 : ℝ)..x, u' s) = u x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) hint_x
    linarith
  have hcs := sq_intervalIntegral_le u' hu' hx0
  rw [hftc] at hcs
  have hint2_x : IntervalIntegrable (fun s => u' s ^ 2) volume 0 x :=
    (hu'.pow 2).intervalIntegrable 0 x
  have hint2_L : IntervalIntegrable (fun s => u' s ^ 2) volume x L :=
    (hu'.pow 2).intervalIntegrable x L
  have htail : 0 ≤ ∫ s in x..L, u' s ^ 2 :=
    intervalIntegral.integral_nonneg hxL fun _ _ => sq_nonneg _
  have hsplit : (∫ s in (0 : ℝ)..x, u' s ^ 2) + (∫ s in x..L, u' s ^ 2) =
      ∫ s in (0 : ℝ)..L, u' s ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals hint2_x hint2_L
  have hmono_int : (∫ s in (0 : ℝ)..x, u' s ^ 2) ≤ ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
    linarith
  have hmono_x : x * (∫ s in (0 : ℝ)..x, u' s ^ 2) ≤
      L * (∫ s in (0 : ℝ)..L, u' s ^ 2) :=
    mul_le_mul hxL hmono_int
      (intervalIntegral.integral_nonneg hx0 fun _ _ => sq_nonneg _)
      (le_trans hx0 hxL)
  exact le_trans hcs hmono_x

/-- **1D Sobolev trace estimate**: the boundary value `u(0)²` is controlled by
the `H¹([0, L])` norm:
`u(0)² ≤ (2 / L) ∫₀ᴸ u² + 2 L ∫₀ᴸ (u')²`. -/
lemma trace_estimate_1D (u u' : ℝ → ℝ)
    (hderiv : ∀ s, HasDerivAt u (u' s) s) (hu' : Continuous u')
    {L : ℝ} (hL : 0 < L) :
    u 0 ^ 2 ≤ (2 / L) * (∫ s in (0 : ℝ)..L, u s ^ 2) +
      2 * L * (∫ s in (0 : ℝ)..L, u' s ^ 2) := by
  have huC : Continuous u := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  have hint2_u : IntervalIntegrable (fun s => u s ^ 2) volume 0 L :=
    (huC.pow 2).intervalIntegrable 0 L
  have hint2_u' : IntervalIntegrable (fun s => u' s ^ 2) volume 0 L :=
    (hu'.pow 2).intervalIntegrable 0 L
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) L,
      u 0 ^ 2 ≤ 2 * u y ^ 2 + 2 * L * ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
    intro y hy
    have hftc : (∫ s in (0 : ℝ)..y, u' s) = u y - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (hu'.intervalIntegrable 0 y)
    have hcs := sq_intervalIntegral_le u' hu' hy.1
    have hmono : (∫ s in (0 : ℝ)..y, u' s ^ 2) ≤ ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
      have h1 : IntervalIntegrable (fun s : ℝ => u' s ^ 2) volume (0 : ℝ) y :=
        (hu'.pow 2).intervalIntegrable 0 y
      have h2 : IntervalIntegrable (fun s : ℝ => u' s ^ 2) volume y L :=
        (hu'.pow 2).intervalIntegrable y L
      have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have h4 : 0 ≤ ∫ s in y..L, u' s ^ 2 :=
        intervalIntegral.integral_nonneg hy.2 fun _ _ => sq_nonneg _
      linarith
    have hyC : 0 ≤ ∫ s in (0 : ℝ)..y, u' s ^ 2 :=
      intervalIntegral.integral_nonneg hy.1 fun _ _ => sq_nonneg _
    have hsq : (u y - u 0) ^ 2 ≤ L * ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
      rw [← hftc]
      exact le_trans hcs (mul_le_mul hy.2 hmono hyC hL.le)
    have htwo : u 0 ^ 2 ≤ 2 * u y ^ 2 + 2 * (u y - u 0) ^ 2 := by
      nlinarith [sq_nonneg (u 0 - 2 * u y)]
    linarith
  have hconst_int : IntervalIntegrable (fun _ : ℝ => u 0 ^ 2) volume 0 L :=
    continuous_const.intervalIntegrable 0 L
  have hrhs_int : IntervalIntegrable
      (fun y : ℝ => 2 * u y ^ 2 + 2 * L * ∫ s in (0 : ℝ)..L, u' s ^ 2) volume 0 L :=
    (hint2_u.const_mul 2).add (continuous_const.intervalIntegrable 0 L)
  have hint_le := intervalIntegral.integral_mono_on hL.le hconst_int hrhs_int hpt
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hint2_u.const_mul 2) (continuous_const.intervalIntegrable 0 L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hint_le
  simp only [smul_eq_mul, sub_zero] at hint_le
  have hdiv : L * u 0 ^ 2 ≤
      2 * (∫ s in (0 : ℝ)..L, u s ^ 2) + 2 * L * L * (∫ s in (0 : ℝ)..L, u' s ^ 2) := by
    linarith
  have hpos := div_le_div_of_nonneg_right hdiv hL.le
  have hL0 : L ≠ 0 := hL.ne'
  have hcalc1 : (L * u 0 ^ 2) / L = u 0 ^ 2 := by field_simp [hL0]
  have hcalc2 : (2 * (∫ s in (0 : ℝ)..L, u s ^ 2) +
        2 * L * L * (∫ s in (0 : ℝ)..L, u' s ^ 2)) / L =
      (2 / L) * (∫ s in (0 : ℝ)..L, u s ^ 2) +
        2 * L * (∫ s in (0 : ℝ)..L, u' s ^ 2) := by
    field_simp [hL0]
  rw [hcalc1, hcalc2] at hpos
  exact hpos

/-! ## B. 3D-box Sobolev H¹ norm -/

/-- Squared `H¹` norm on a closed 3D box `I`: `∫_I (u² + ∑ᵢ (∂ᵢu)²) dx`. -/
noncomputable def sobolevH1NormSq3D
    (u : SpaceChart → ℝ) (grad : SpaceChart → SpaceChart) (I : BoxIntegral.Box (Fin 3)) : ℝ :=
  ∫ x in BoxIntegral.Box.Icc I, waveEnergy3DIntegrand u grad x

lemma sobolevH1NormSq3D_nonneg
    (u : SpaceChart → ℝ) (grad : SpaceChart → SpaceChart) (I : BoxIntegral.Box (Fin 3)) :
    0 ≤ sobolevH1NormSq3D u grad I := by
  rw [sobolevH1NormSq3D]
  apply setIntegral_nonneg measurableSet_Icc
  intro x _
  rw [waveEnergy3DIntegrand]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma l2_le_sobolevH1_3D
    (u : SpaceChart → ℝ) (grad : SpaceChart → SpaceChart) (I : BoxIntegral.Box (Fin 3))
    (hu : IntegrableOn (fun x => u x ^ 2) (BoxIntegral.Box.Icc I))
    (hg : IntegrableOn (fun x => ∑ i : Fin 3, grad x i ^ 2) (BoxIntegral.Box.Icc I)) :
    (∫ x in BoxIntegral.Box.Icc I, u x ^ 2) ≤ sobolevH1NormSq3D u grad I := by
  rw [sobolevH1NormSq3D]; simp only [waveEnergy3DIntegrand]
  rw [integral_add hu hg]
  have hnn : 0 ≤ ∫ x in BoxIntegral.Box.Icc I, ∑ i : Fin 3, grad x i ^ 2 := by
    apply setIntegral_nonneg measurableSet_Icc
    intro x _
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

lemma grad_le_sobolevH1_3D
    (u : SpaceChart → ℝ) (grad : SpaceChart → SpaceChart) (I : BoxIntegral.Box (Fin 3))
    (hu : IntegrableOn (fun x => u x ^ 2) (BoxIntegral.Box.Icc I))
    (hg : IntegrableOn (fun x => ∑ i : Fin 3, grad x i ^ 2) (BoxIntegral.Box.Icc I)) :
    (∫ x in BoxIntegral.Box.Icc I, ∑ i : Fin 3, grad x i ^ 2) ≤
      sobolevH1NormSq3D u grad I := by
  rw [sobolevH1NormSq3D]; simp only [waveEnergy3DIntegrand]
  rw [integral_add hu hg]
  have hnn : 0 ≤ ∫ x in BoxIntegral.Box.Icc I, u x ^ 2 := by
    apply setIntegral_nonneg measurableSet_Icc
    intro x _
    exact sq_nonneg _
  linarith

/-! ## C. Derived 3D spatial curvature and ADM constraint operators -/

/-- Spatial Riemann curvature tensor `³R^a_{bcd}` computed from a 3-metric field. -/
noncomputable def spatialRiemannOf (h hinv : SpaceChart → Tensor2 3)
    (x : SpaceChart) (a b c d : Fin 3) : ℝ :=
  riemann h hinv x a b c d

/-- Spatial Ricci tensor `³Ric_{ab}` computed from a 3-metric field. -/
noncomputable def spatialRicciOf (h hinv : SpaceChart → Tensor2 3)
    (x : SpaceChart) (a b : Fin 3) : ℝ :=
  ricciTensor h hinv x a b

/-- Spatial scalar curvature `³R` computed from a 3-metric field. -/
noncomputable def spatialScalarCurvOf (h hinv : SpaceChart → Tensor2 3)
    (x : SpaceChart) : ℝ :=
  ricciScalar h hinv x

/-- ADM Hamiltonian constraint functional
`H(h, K) = ³R(h) + (tr K)² - K_{ij} K^{ij}`, with `³R(h)` derived from the
3-metric field `h`. -/
noncomputable def hamiltonianConstraintOf (h hinv K : SpaceChart → Tensor2 3)
    (x : SpaceChart) : ℝ :=
  spatialScalarCurvOf h hinv x
    + (∑ i : Fin 3, ∑ j : Fin 3, hinv x i j * K x i j) ^ 2
    - ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        hinv x i a * hinv x j b * K x i j * K x a b

/-- ADM momentum constraint functional
`M_i(h, K) = ∂_j (h^{jk} K_{ik}) - ∂_i (tr K)`, with `tr K` and `∂K` derived
directly from the fields `hinv` and `K`. -/
noncomputable def momentumConstraintOf (hinv K : SpaceChart → Tensor2 3)
    (x : SpaceChart) (i : Fin 3) : ℝ :=
  (∑ j : Fin 3, ∑ k : Fin 3,
      CoordinateCurvature.coordDeriv j (fun y => hinv y j k * K y i k) x)
    - CoordinateCurvature.coordDeriv i (fun y => ∑ j : Fin 3, ∑ k : Fin 3, hinv y j k * K y j k) x

/-- Flat Minkowski slice data with zero extrinsic curvature satisfy both
derived ADM constraints identically. -/
lemma minkowskiChart_spatial_constraints_zero (x : SpaceChart) :
    hamiltonianConstraintOf minkowskiChart.spatialMetricField
        (fun _ => euclideanMetric3.ginv) (fun _ => 0) x = 0 ∧
      ∀ i : Fin 3, momentumConstraintOf (fun _ => euclideanMetric3.ginv)
        (fun _ => 0) x i = 0 := by
  constructor
  · have hconst : ∀ y : SpaceChart, minkowskiChart.spatialMetricField y = euclideanMetric3.g := by
      intro y
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [ChartSpacetime.spatialMetricField, ChartSpacetime.coordinateMetric,
          minkowskiChart, minkowski, euclideanMetric3, minkowskiMetric4_apply]
    have hS : spatialScalarCurvOf minkowskiChart.spatialMetricField
        (fun _ => euclideanMetric3.ginv) x = 0 :=
      ricciScalar_const minkowskiChart.spatialMetricField
        (fun _ => euclideanMetric3.ginv) euclideanMetric3.g hconst x
    simp [hamiltonianConstraintOf, hS]
  · intro i
    simp [momentumConstraintOf, CoordinateCurvature.coordDeriv_const]

/-! ## D. Solving the nonlinear constraints -/

/-- Squared Euclidean radius `r² = x₀² + x₁² + x₂²` in 3D space. -/
noncomputable def norm3Sq (x : SpaceChart) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

lemma norm3Sq_nonneg (x : SpaceChart) : 0 ≤ norm3Sq x := by
  rw [norm3Sq]
  positivity

lemma norm3Sq_pos {x : SpaceChart} (hx : norm3Sq x ≠ 0) : 0 < norm3Sq x :=
  lt_of_le_of_ne (norm3Sq_nonneg x) hx.symm

lemma norm3Sq_update_hasDerivAt (x : SpaceChart) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => norm3Sq (Function.update x i s)) (2 * x i) (x i) := by
  fin_cases i
  · change HasDerivAt (fun s : ℝ => norm3Sq (Function.update x 0 s)) (2 * x 0) (x 0)
    have hfun : (fun s : ℝ => norm3Sq (Function.update x 0 s)) =
        fun s : ℝ => s ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
      funext s; simp [norm3Sq]; ring
    rw [hfun]
    simpa using ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2 + x 2 ^ 2))
  · change HasDerivAt (fun s : ℝ => norm3Sq (Function.update x 1 s)) (2 * x 1) (x 1)
    have hfun : (fun s : ℝ => norm3Sq (Function.update x 1 s)) =
        fun s : ℝ => s ^ 2 + (x 0 ^ 2 + x 2 ^ 2) := by
      funext s; simp [norm3Sq]; ring
    rw [hfun]
    simpa using ((hasDerivAt_pow 2 (x 1)).add_const (x 0 ^ 2 + x 2 ^ 2))
  · change HasDerivAt (fun s : ℝ => norm3Sq (Function.update x 2 s)) (2 * x 2) (x 2)
    have hfun : (fun s : ℝ => norm3Sq (Function.update x 2 s)) =
        fun s : ℝ => s ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by
      funext s; simp [norm3Sq]; ring
    rw [hfun]
    simpa using ((hasDerivAt_pow 2 (x 2)).add_const (x 0 ^ 2 + x 1 ^ 2))

lemma norm3Sq_update_ne_zero {x : SpaceChart} (hx : norm3Sq x ≠ 0) (i : Fin 3) :
    ∃ ε > 0, ∀ s ∈ Metric.ball (x i) ε, norm3Sq (Function.update x i s) ≠ 0 := by
  have hcont : ContinuousAt (fun s : ℝ => norm3Sq (Function.update x i s)) (x i) :=
    (norm3Sq_update_hasDerivAt x i).continuousAt
  have hev : ∀ᶠ s in 𝓝 (x i), norm3Sq (Function.update x i s) ≠ 0 := by
    apply hcont.eventually_ne
    simpa using hx
  exact Metric.mem_nhds_iff.mp hev

/-- **Brill–Lindquist / Lichnerowicz harmonic conformal factor** on `ℝ³ \ {0}`:
`φ(x) = 1 + M / (2 √(x₀² + x₁² + x₂²))`.  Solving the Lichnerowicz vacuum
constraint `Δ φ = 0` yields conformally flat time-symmetric initial data
`h_{ij} = φ⁴ δ_{ij}` with vanishing scalar curvature.  This is the conformal
factor of [ref: BrillLindquist1963]; the Lichnerowicz form of the conformal
constraint is [ref: Gourgoulhon2012, Ch. 4]. -/
noncomputable def brillLindquistPhi (M : ℝ) (x : SpaceChart) : ℝ :=
  1 + M / (2 * Real.sqrt (norm3Sq x))

lemma coordDeriv_brillLindquistPhi (M : ℝ) {x : SpaceChart} (hx : norm3Sq x ≠ 0) (i : Fin 3) :
    coordDeriv (brillLindquistPhi M) i x =
      -(M / 2) * x i / Real.sqrt (norm3Sq x) ^ 3 := by
  have hrpos : 0 < norm3Sq x := norm3Sq_pos hx
  have hsqrt : Real.sqrt (norm3Sq x) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hs0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (norm3Sq (Function.update x i (x i)))))
      (norm3Sq (Function.update x i (x i))) := by
    simpa [Function.update_eq_self] using Real.hasDerivAt_sqrt hx
  have hs1 := hs0.comp (x i) (norm3Sq_update_hasDerivAt x i)
  simp only [Function.update_eq_self] at hs1
  have hsq : HasDerivAt (fun s : ℝ => 2 * Real.sqrt (norm3Sq (Function.update x i s)))
      (2 * (1 / (2 * Real.sqrt (norm3Sq x)) * (2 * x i))) (x i) :=
    hs1.const_mul 2
  have hinv : HasDerivAt (fun s : ℝ => (2 * Real.sqrt (norm3Sq (Function.update x i s)))⁻¹)
      (-(2 * (1 / (2 * Real.sqrt (norm3Sq x)) * (2 * x i))) /
        (2 * Real.sqrt (norm3Sq x)) ^ 2) (x i) := by
    have h := hsq.fun_inv (by simpa [Function.update_eq_self] using mul_ne_zero two_ne_zero hsqrt)
    simpa [Function.update_eq_self] using h
  have hfull : HasDerivAt (fun s : ℝ => brillLindquistPhi M (Function.update x i s))
      (-(M / 2) * x i / Real.sqrt (norm3Sq x) ^ 3) (x i) := by
    have hfun : (fun s : ℝ => brillLindquistPhi M (Function.update x i s)) =
        fun s : ℝ => 1 + M * (2 * Real.sqrt (norm3Sq (Function.update x i s)))⁻¹ := by
      funext s; simp [brillLindquistPhi, div_eq_mul_inv]
    rw [hfun]
    have hm := (hinv.const_mul M).const_add 1
    convert hm using 1
    have hsq_sq : Real.sqrt (norm3Sq x) ^ 2 = norm3Sq x := Real.sq_sqrt hrpos.le
    have hpow3 : Real.sqrt (norm3Sq x) ^ 3 = norm3Sq x * Real.sqrt (norm3Sq x) := by
      calc Real.sqrt (norm3Sq x) ^ 3 = Real.sqrt (norm3Sq x) ^ 2 * Real.sqrt (norm3Sq x) := by ring
        _ = norm3Sq x * Real.sqrt (norm3Sq x) := by rw [hsq_sq]
    rw [hpow3]
    field_simp [hsqrt]
    rw [hsq_sq]
  exact hfull.deriv

/-- **Solution of the Lichnerowicz–Brill–Lindquist vacuum constraint PDE**:
`Δ φ = 0` everywhere on `ℝ³ \ {0}`. -/
lemma spatialLaplacian3D_brillLindquistPhi (M : ℝ) {x : SpaceChart} (hx : norm3Sq x ≠ 0) :
    spatialLaplacian3D (brillLindquistPhi M) x = 0 := by
  have hrpos : 0 < norm3Sq x := norm3Sq_pos hx
  have hsqrt : Real.sqrt (norm3Sq x) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hcoord2 : ∀ i : Fin 3, coordDeriv2 (brillLindquistPhi M) i x =
      (M / 2) * (3 * x i ^ 2 - norm3Sq x) / Real.sqrt (norm3Sq x) ^ 5 := by
    intro i
    obtain ⟨ε, hε, hball⟩ := norm3Sq_update_ne_zero hx i
    have hev : (fun s : ℝ => coordDeriv (brillLindquistPhi M) i (Function.update x i s)) =ᶠ[𝓝 (x i)]
        fun s : ℝ => -(M / 2) * (Function.update x i s i) /
          Real.sqrt (norm3Sq (Function.update x i s)) ^ 3 := by
      filter_upwards [Metric.ball_mem_nhds (x i) hε] with s hs
      exact coordDeriv_brillLindquistPhi M (hball s hs) i
    rw [coordDeriv2, coordDeriv, hev.deriv_eq]
    have hxi : HasDerivAt (fun s : ℝ => -(M / 2) * Function.update x i s i) (-(M / 2)) (x i) := by
      have hfun : (fun s : ℝ => -(M / 2) * Function.update x i s i) =
          fun s : ℝ => -(M / 2) * s := by
        funext s; simp
      rw [hfun]
      simpa using (hasDerivAt_id (x i)).const_mul (-(M / 2))
    have hs0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (norm3Sq (Function.update x i (x i)))))
        (norm3Sq (Function.update x i (x i))) := by
      simpa [Function.update_eq_self] using Real.hasDerivAt_sqrt hx
    have hsqrt_u := hs0.comp (x i) (norm3Sq_update_hasDerivAt x i)
    have hpow3 : HasDerivAt
        (fun s : ℝ => Real.sqrt (norm3Sq (Function.update x i s)) ^ 3)
        (3 * Real.sqrt (norm3Sq (Function.update x i (x i))) ^ 2 *
          (1 / (2 * Real.sqrt (norm3Sq (Function.update x i (x i)))) * (2 * x i))) (x i) :=
      (hasDerivAt_pow 3 _).comp (x i) hsqrt_u
    have hquot := hxi.div hpow3 (by simpa [Function.update_eq_self] using pow_ne_zero 3 hsqrt)
    convert hquot.deriv using 1
    simp only [Function.update_eq_self]
    have hsq2 : Real.sqrt (norm3Sq x) ^ 2 = norm3Sq x := Real.sq_sqrt hrpos.le
    have hpow5 : Real.sqrt (norm3Sq x) ^ 5 = norm3Sq x * Real.sqrt (norm3Sq x) ^ 3 := by
      calc Real.sqrt (norm3Sq x) ^ 5 = Real.sqrt (norm3Sq x) ^ 2
        * Real.sqrt (norm3Sq x) ^ 3 := by ring
        _ = norm3Sq x * Real.sqrt (norm3Sq x) ^ 3 := by rw [hsq2]
    have hpow6 : (Real.sqrt (norm3Sq x) ^ 3) ^ 2 = norm3Sq x * Real.sqrt (norm3Sq x) ^ 4 := by
      calc (Real.sqrt (norm3Sq x) ^ 3) ^ 2 = Real.sqrt (norm3Sq x) ^ 2
        * Real.sqrt (norm3Sq x) ^ 4 := by ring
        _ = norm3Sq x * Real.sqrt (norm3Sq x) ^ 4 := by rw [hsq2]
    field_simp [hsqrt]
    rw [hsq2]
    ring
  rw [spatialLaplacian3D]
  rw [Fin.sum_univ_three, hcoord2 0, hcoord2 1, hcoord2 2]
  have hn : norm3Sq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := rfl
  rw [hn]
  ring

/-- Curved 3D Schwarzschild–de Sitter spatial slice `ds² = dr²/f + r² dθ² + r² sin²θ dφ²`
in coordinates `(r, θ, φ)` (`x 0 = r`, `x 1 = θ`, `x 2 = φ`). -/
noncomputable def sdsSpatialMetric (M Λ : ℝ) (x : SpaceChart) : Tensor2 3 :=
  fun i j =>
    if i = j then
      if i = 0 then ((sdsSpacetime M Λ).metricFn (x 0))⁻¹
      else if i = 1 then (x 0) ^ 2
      else (x 0) ^ 2 * Real.sin (x 1) ^ 2
    else 0

/-- Inverse of `sdsSpatialMetric`. -/
noncomputable def sdsSpatialMetricInv (M Λ : ℝ) (x : SpaceChart) : Tensor2 3 :=
  fun i j =>
    if i = j then
      if i = 0 then (sdsSpacetime M Λ).metricFn (x 0)
      else if i = 1 then ((x 0) ^ 2)⁻¹
      else ((x 0) ^ 2 * Real.sin (x 1) ^ 2)⁻¹
    else 0

/-- Closed-form 3D Christoffel symbols of `sdsSpatialMetric`. -/
noncomputable def sdsSpatialG (M Λ : ℝ) (x : SpaceChart) (k i j : Fin 3) : ℝ :=
  if k = 0 then
    if i = 0 ∧ j = 0 then
      -((sdsSpacetime M Λ).metricFnHalfDeriv (x 0) / (sdsSpacetime M Λ).metricFn (x 0))
    else if i = 1 ∧ j = 1 then -(x 0 * (sdsSpacetime M Λ).metricFn (x 0))
    else if i = 2 ∧ j = 2 then -(x 0 * Real.sin (x 1) ^ 2 * (sdsSpacetime M Λ).metricFn (x 0))
    else 0
  else if k = 1 then
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / x 0
    else if i = 2 ∧ j = 2 then -(Real.sin (x 1) * Real.cos (x 1))
    else 0
  else
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / x 0
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then Real.cos (x 1) / Real.sin (x 1)
    else 0

lemma pd_sdsSpatial_00 (M Λ : ℝ) (x : SpaceChart) (hr : x 0 ≠ 0)
    (hf : (sdsSpacetime M Λ).metricFn (x 0) ≠ 0) :
    CoordinateCurvature.coordDeriv 0 (fun y => ((sdsSpacetime M Λ).metricFn (y 0))⁻¹) x =
      -(2 * (sdsSpacetime M Λ).metricFnHalfDeriv (x 0)) /
        (sdsSpacetime M Λ).metricFn (x 0) ^ 2 := by
  have hd := ((sdsSpacetime M Λ).hasDerivAt_metricFn (x 0) hr).fun_inv hf
  have hfun : (fun s : ℝ => ((sdsSpacetime M Λ).metricFn (Function.update x 0 s 0))⁻¹) =
      fun s : ℝ => ((sdsSpacetime M Λ).metricFn s)⁻¹ := by
    funext s; simp
  rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun, hd.deriv]

lemma christoffel_eq_sdsSpatialG (M Λ : ℝ) (x : SpaceChart) (hr : x 0 ≠ 0)
    (hf : (sdsSpacetime M Λ).metricFn (x 0) ≠ 0) (hsin : Real.sin (x 1) ≠ 0)
    (k i j : Fin 3) :
    GeneralRelativity.Metrics.christoffel (sdsSpatialMetric M Λ) (sdsSpatialMetricInv M Λ) x k i j =
      sdsSpatialG M Λ x k i j := by
  have h0_00 := pd_sdsSpatial_00 M Λ x hr hf
  have h0_11 : CoordinateCurvature.coordDeriv 0 (fun y : SpaceChart => y 0 ^ 2) x = 2 * x 0 := by
    have hfun : (fun s : ℝ => Function.update x 0 s 0 ^ 2) = fun s => s ^ 2 := by
      funext s; simp
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd := hasDerivAt_pow 2 (x 0)
    convert hd.deriv using 1
    ring
  have h0_22 : CoordinateCurvature.coordDeriv 0 (fun y : SpaceChart => y 0 ^ 2
    * Real.sin (y 1) ^ 2) x =
      2 * x 0 * Real.sin (x 1) ^ 2 := by
    have hfun : (fun s : ℝ => Function.update x 0 s 0 ^ 2 *
        Real.sin (Function.update x 0 s 1) ^ 2) = fun s => s ^ 2 * Real.sin (x 1) ^ 2 := by
      funext s; simp
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd := (hasDerivAt_pow 2 (x 0)).mul_const (Real.sin (x 1) ^ 2)
    convert hd.deriv using 1
    ring
  have h1_22 : CoordinateCurvature.coordDeriv 1 (fun y : SpaceChart => y 0 ^ 2
    * Real.sin (y 1) ^ 2) x =
      2 * x 0 ^ 2 * Real.sin (x 1) * Real.cos (x 1) := by
    have hfun : (fun s : ℝ => Function.update x 1 s 0 ^ 2 *
        Real.sin (Function.update x 1 s 1) ^ 2) = fun s => x 0 ^ 2 * Real.sin s ^ 2 := by
      funext s; simp
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd :=
      (CoordinateCurvature.hasDerivAt_sin_sq (x 1)).const_mul (x 0 ^ 2)
    convert hd.deriv using 1
    ring
  have h2_22 : CoordinateCurvature.coordDeriv 2 (fun y : SpaceChart => y 0 ^ 2
    * Real.sin (y 1) ^ 2) x = 0 := by
    have hfun : (fun s : ℝ => Function.update x 2 s 0 ^ 2 *
        Real.sin (Function.update x 2 s 1) ^ 2) = fun _ => x 0 ^ 2 * Real.sin (x 1) ^ 2 := by
      funext s; simp
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun, deriv_const']
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [christoffel, sdsSpatialMetric, sdsSpatialMetricInv,
      sdsSpatialG, h0_00, h0_11, h0_22, h1_22, h2_22] <;>
    (try simp [CoordinateCurvature.coordDeriv_eq_deriv_update]) <;>
    field_simp [hr, hf, hsin]

lemma pd_christoffel_eq_pd_sdsSpatialG (M Λ : ℝ) (x : SpaceChart) (hr : x 0 ≠ 0)
    (hf : (sdsSpacetime M Λ).metricFn (x 0) ≠ 0) (hsin : Real.sin (x 1) ≠ 0)
    (μ k i j : Fin 3) :
    CoordinateCurvature.coordDeriv μ
        (fun y => GeneralRelativity.Metrics.christoffel (sdsSpatialMetric M Λ)
          (sdsSpatialMetricInv M Λ) y k i j) x =
      CoordinateCurvature.coordDeriv μ (fun y => sdsSpatialG M Λ y k i j) x := by
  have hev_r : ∀ᶠ r in 𝓝 (x 0), r ≠ 0 ∧ (sdsSpacetime M Λ).metricFn r ≠ 0 := by
    have h1 : ∀ᶠ r in 𝓝 (x 0), r ≠ 0 := continuousAt_id.eventually_ne hr
    have h2 : ∀ᶠ r in 𝓝 (x 0), (sdsSpacetime M Λ).metricFn r ≠ 0 :=
      ((sdsSpacetime M Λ).hasDerivAt_metricFn (x 0) hr).continuousAt.eventually_ne hf
    exact h1.and h2
  have hev_th : ∀ᶠ th in 𝓝 (x 1), Real.sin th ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hsin
  have hcont : ∀ p : Fin 3,
    ContinuousAt (fun y : SpaceChart => y p) x := fun p => continuousAt_apply p x
  have hev_y : ∀ᶠ y in 𝓝 x,
      y 0 ≠ 0 ∧ (sdsSpacetime M Λ).metricFn (y 0) ≠ 0 ∧ Real.sin (y 1) ≠ 0 := by
    have hr' := (hcont 0).eventually hev_r
    have hth' := (hcont 1).eventually hev_th
    filter_upwards [hr', hth'] with y hy1 hy2
    exact ⟨hy1.1, hy1.2, hy2⟩
  apply CoordinateCurvature.coordDeriv_congr_nhds μ x
  filter_upwards [hev_y] with y hy
  exact christoffel_eq_sdsSpatialG M Λ y hy.1 hy.2.1 hy.2.2 k i j

/-- Complete closed-form derivative table `∂_μ sdsSpatialG^k_{ij}` for `μ, k, i, j : Fin 3`. -/
noncomputable def sdsSpatialDG (M Λ : ℝ) (μ : Fin 3) (x : SpaceChart)
    (k i j : Fin 3) : ℝ :=
  if μ = 0 then
    if k = 0 then
      if i = 0 ∧ j = 0 then
        -(((-2 * M / (x 0) ^ 3 - Λ / 3) * (sdsSpacetime M Λ).metricFn (x 0) -
            2 * (sdsSpacetime M Λ).metricFnHalfDeriv (x 0) ^ 2) /
          (sdsSpacetime M Λ).metricFn (x 0) ^ 2)
      else if i = 1 ∧ j = 1 then
        -((sdsSpacetime M Λ).metricFn (x 0) +
          2 * x 0 * (sdsSpacetime M Λ).metricFnHalfDeriv (x 0))
      else if i = 2 ∧ j = 2 then
        -(Real.sin (x 1) ^ 2 * ((sdsSpacetime M Λ).metricFn (x 0) +
          2 * x 0 * (sdsSpacetime M Λ).metricFnHalfDeriv (x 0)))
      else 0
    else if k = 1 then
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -(1 / x 0 ^ 2) else 0
    else
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -(1 / x 0 ^ 2) else 0
  else if μ = 1 then
    if k = 0 then
      if i = 2 ∧ j = 2 then
        -(2 * x 0 * Real.sin (x 1) * Real.cos (x 1) *
          (sdsSpacetime M Λ).metricFn (x 0))
      else 0
    else if k = 1 then
      if i = 2 ∧ j = 2 then -(Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2) else 0
    else
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -(1 / Real.sin (x 1) ^ 2) else 0
  else 0

lemma pd_sdsSpatialG_eq_sdsSpatialDG_0 (M Λ : ℝ) (x : SpaceChart) (hr : x 0 ≠ 0)
    (hf : (sdsSpacetime M Λ).metricFn (x 0) ≠ 0) (k i j : Fin 3) :
    CoordinateCurvature.coordDeriv 0 (fun y => sdsSpatialG M Λ y k i j) x =
      sdsSpatialDG M Λ 0 x k i j := by
  have h000 : CoordinateCurvature.coordDeriv 0 (fun y => sdsSpatialG M Λ y 0 0 0) x =
      sdsSpatialDG M Λ 0 x 0 0 0 := by
    have hfun : (fun s : ℝ => sdsSpatialG M Λ (Function.update x 0 s) 0 0 0) =
        fun s : ℝ => -((sdsSpacetime M Λ).metricFnHalfDeriv s /
          (sdsSpacetime M Λ).metricFn s) := by
      funext s; simp [sdsSpatialG]
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd := (((sdsSpacetime M Λ).hasDerivAt_metricFnHalfDeriv (x 0) hr).fun_div
      ((sdsSpacetime M Λ).hasDerivAt_metricFn (x 0) hr) hf).fun_neg
    convert hd.deriv using 1
    simp [sdsSpatialDG]
    ring
  have h011 : CoordinateCurvature.coordDeriv 0 (fun y => sdsSpatialG M Λ y 0 1 1) x =
      sdsSpatialDG M Λ 0 x 0 1 1 := by
    have hfun : (fun s : ℝ => sdsSpatialG M Λ (Function.update x 0 s) 0 1 1) =
        fun s : ℝ => -(s * (sdsSpacetime M Λ).metricFn s) := by
      funext s; simp [sdsSpatialG]
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd := ((hasDerivAt_id' (x 0)).fun_mul
      ((sdsSpacetime M Λ).hasDerivAt_metricFn (x 0) hr)).fun_neg
    rw [hd.deriv]
    dsimp [sdsSpatialDG]
    ring
  have h022 : CoordinateCurvature.coordDeriv 0 (fun y => sdsSpatialG M Λ y 0 2 2) x =
      sdsSpatialDG M Λ 0 x 0 2 2 := by
    have hfun : (fun s : ℝ => sdsSpatialG M Λ (Function.update x 0 s) 0 2 2) =
        fun s : ℝ => -(Real.sin (x 1) ^ 2 * (s * (sdsSpacetime M Λ).metricFn s)) := by
      funext s; simp [sdsSpatialG]; ring
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd := (((hasDerivAt_id' (x 0)).fun_mul
      ((sdsSpacetime M Λ).hasDerivAt_metricFn (x 0) hr)).const_mul
        (Real.sin (x 1) ^ 2)).fun_neg
    rw [hd.deriv]
    dsimp [sdsSpatialDG]
    ring
  have h101 : CoordinateCurvature.coordDeriv 0 (fun y => sdsSpatialG M Λ y 1 0 1) x =
      sdsSpatialDG M Λ 0 x 1 0 1 := by
    have hfun : (fun s : ℝ => sdsSpatialG M Λ (Function.update x 0 s) 1 0 1) =
        fun s : ℝ => s⁻¹ := by funext s; simp [sdsSpatialG]
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun, (hasDerivAt_inv hr).deriv]
    simp [sdsSpatialDG, one_div]
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals first
    | exact h000 | exact h011 | exact h022
    | exact h101
    | simp [CoordinateCurvature.coordDeriv_eq_deriv_update, sdsSpatialG, sdsSpatialDG]

lemma pd_sdsSpatialG_eq_sdsSpatialDG_1 (M Λ : ℝ) (x : SpaceChart)
    (hsin : Real.sin (x 1) ≠ 0) (k i j : Fin 3) :
    CoordinateCurvature.coordDeriv 1 (fun y => sdsSpatialG M Λ y k i j) x =
      sdsSpatialDG M Λ 1 x k i j := by
  have h022 : CoordinateCurvature.coordDeriv 1 (fun y => sdsSpatialG M Λ y 0 2 2) x =
      sdsSpatialDG M Λ 1 x 0 2 2 := by
    have hfun : (fun s : ℝ => sdsSpatialG M Λ (Function.update x 1 s) 0 2 2) =
        fun s : ℝ => -(x 0 * (sdsSpacetime M Λ).metricFn (x 0) * Real.sin s ^ 2) := by
      funext s; simp [sdsSpatialG]; ring
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd :=
      ((CoordinateCurvature.hasDerivAt_sin_sq (x 1)).const_mul
        (x 0 * (sdsSpacetime M Λ).metricFn (x 0))).fun_neg
    convert hd.deriv using 1
    simp [sdsSpatialDG]
    ring
  have h122 : CoordinateCurvature.coordDeriv 1 (fun y => sdsSpatialG M Λ y 1 2 2) x =
      sdsSpatialDG M Λ 1 x 1 2 2 := by
    have hfun : (fun s : ℝ => sdsSpatialG M Λ (Function.update x 1 s) 1 2 2) =
        fun s : ℝ => -(Real.sin s * Real.cos s) := by funext s; simp [sdsSpatialG]
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd := ((Real.hasDerivAt_sin (x 1)).fun_mul (Real.hasDerivAt_cos (x 1))).fun_neg
    convert hd.deriv using 1
    simp [sdsSpatialDG]
    ring
  have h212 : CoordinateCurvature.coordDeriv 1 (fun y => sdsSpatialG M Λ y 2 1 2) x =
      sdsSpatialDG M Λ 1 x 2 1 2 := by
    have hfun : (fun s : ℝ => sdsSpatialG M Λ (Function.update x 1 s) 2 1 2) =
        fun s : ℝ => Real.cos s / Real.sin s := by funext s; simp [sdsSpatialG]
    rw [CoordinateCurvature.coordDeriv_eq_of_slice_eq hfun]
    have hd := (Real.hasDerivAt_cos (x 1)).fun_div (Real.hasDerivAt_sin (x 1)) hsin
    have hcos_sin : -Real.sin (x 1) * Real.sin (x 1) - Real.cos (x 1) * Real.cos (x 1) =
        -(Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2) := by ring
    rw [hd.deriv, hcos_sin, Real.sin_sq_add_cos_sq]
    simp [sdsSpatialDG]
    ring
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals first
    | exact h022 | exact h122 | exact h212
    | simp [CoordinateCurvature.coordDeriv_eq_deriv_update, sdsSpatialG, sdsSpatialDG]

lemma pd_sdsSpatialG_eq_sdsSpatialDG_2 (M Λ : ℝ) (x : SpaceChart) (k i j : Fin 3) :
    CoordinateCurvature.coordDeriv 2 (fun y => sdsSpatialG M Λ y k i j) x =
      sdsSpatialDG M Λ 2 x k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [CoordinateCurvature.coordDeriv_eq_deriv_update, sdsSpatialG, sdsSpatialDG]

lemma pd_sdsSpatialG_eq_sdsSpatialDG (M Λ : ℝ) (x : SpaceChart) (hr : x 0 ≠ 0)
    (hf : (sdsSpacetime M Λ).metricFn (x 0) ≠ 0) (hsin : Real.sin (x 1) ≠ 0)
    (μ k i j : Fin 3) :
    CoordinateCurvature.coordDeriv μ (fun y => sdsSpatialG M Λ y k i j) x =
      sdsSpatialDG M Λ μ x k i j := by
  fin_cases μ
  · exact pd_sdsSpatialG_eq_sdsSpatialDG_0 M Λ x hr hf k i j
  · exact pd_sdsSpatialG_eq_sdsSpatialDG_1 M Λ x hsin k i j
  · exact pd_sdsSpatialG_eq_sdsSpatialDG_2 M Λ x k i j

/-- **3D spatial scalar curvature of the Schwarzschild–de Sitter slice**:
`³R = 2 Λ` directly from `sdsSpatialMetric`.  In particular, at `Λ = 0` it gives
nontrivial curved 3D vacuum initial data (`³R = 0` while `³Ric_{00} ≠ 0` for
`M ≠ 0`).  The induced-metric curvature of such a slice is [ref: Gourgoulhon2012,
Ch. 4]. -/
lemma spatialScalarCurvOf_sdsSpatial (M Λ : ℝ) (x : SpaceChart) (hr : x 0 ≠ 0)
    (hf : (sdsSpacetime M Λ).metricFn (x 0) ≠ 0) (hsin : Real.sin (x 1) ≠ 0) :
    spatialScalarCurvOf (sdsSpatialMetric M Λ) (sdsSpatialMetricInv M Λ) x = 2 * Λ := by
  have hG : ∀ k i j,
      GeneralRelativity.Metrics.christoffel (sdsSpatialMetric M Λ) (sdsSpatialMetricInv M Λ) x k i
          j =
        sdsSpatialG M Λ x k i j :=
    christoffel_eq_sdsSpatialG M Λ x hr hf hsin
  have hpd : ∀ μ k i j,
      CoordinateCurvature.coordDeriv μ (fun y => GeneralRelativity.Metrics.christoffel
          (sdsSpatialMetric M
        Λ)
          (sdsSpatialMetricInv M Λ) y k i j) x =
        sdsSpatialDG M Λ μ x k i j := by
    intro μ k i j
    rw [pd_christoffel_eq_pd_sdsSpatialG M Λ x hr hf hsin μ k i j,
      pd_sdsSpatialG_eq_sdsSpatialDG M Λ x hr hf hsin μ k i j]
  have hcos_sq : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (x 1)
  have hric00 : ricciTensor (sdsSpatialMetric M Λ) (sdsSpatialMetricInv M Λ) x 0
    0 =
      -(2 * (sdsSpacetime M Λ).metricFnHalfDeriv (x 0) /
        (x 0 * (sdsSpacetime M Λ).metricFn (x 0))) := by
    simp [ricciTensor, riemann, Fin.sum_univ_three,
      hpd, hG, sdsSpatialG, sdsSpatialDG]
    field_simp [hr, hf]
    ring
  have hric11 : ricciTensor (sdsSpatialMetric M Λ) (sdsSpatialMetricInv M Λ) x 1
    1 =
      1 - (sdsSpacetime M Λ).metricFn (x 0) -
        x 0 * (sdsSpacetime M Λ).metricFnHalfDeriv (x 0) := by
    simp [ricciTensor, riemann, Fin.sum_univ_three,
      hpd, hG, sdsSpatialG, sdsSpatialDG]
    field_simp [hr, hsin]
    rw [hcos_sq]
    ring
  have hric22 : ricciTensor (sdsSpatialMetric M Λ) (sdsSpatialMetricInv M Λ) x 2
    2 =
      Real.sin (x 1) ^ 2 * (1 - (sdsSpacetime M Λ).metricFn (x 0) -
        x 0 * (sdsSpacetime M Λ).metricFnHalfDeriv (x 0)) := by
    simp [ricciTensor, riemann, Fin.sum_univ_three,
      hpd, hG, sdsSpatialG, sdsSpatialDG]
    field_simp [hr, hsin]
    rw [hcos_sq]
    ring
  have hoff : ∀ σ ν : Fin 3, σ ≠ ν →
      ricciTensor (sdsSpatialMetric M Λ) (sdsSpatialMetricInv M Λ) x σ ν
        = 0 := by
    intro σ ν hne
    fin_cases σ <;> fin_cases ν
    · exact absurd rfl hne
    · simp [ricciTensor, riemann, Fin.sum_univ_three,
        hpd, hG, sdsSpatialG, sdsSpatialDG]
    · simp [ricciTensor, riemann, Fin.sum_univ_three,
        hpd, hG, sdsSpatialG, sdsSpatialDG]
    · simp [ricciTensor, riemann, Fin.sum_univ_three,
        hpd, hG, sdsSpatialG, sdsSpatialDG]
      ring
    · exact absurd rfl hne
    · simp [ricciTensor, riemann, Fin.sum_univ_three,
        hpd, hG, sdsSpatialG, sdsSpatialDG]
    · simp [ricciTensor, riemann, Fin.sum_univ_three,
        hpd, hG, sdsSpatialG, sdsSpatialDG]
    · simp [ricciTensor, riemann, Fin.sum_univ_three,
        hpd, hG, sdsSpatialG, sdsSpatialDG]
    · exact absurd rfl hne
  simp [spatialScalarCurvOf, ricciScalar, Fin.sum_univ_three,
    sdsSpatialMetricInv,
    hric00, hric11, hric22]
  field_simp [hr, hf, hsin]
  simp only [SchwarzschildDeSitter.SchwarzschildDeSitterSpacetime.metricFn,
    SchwarzschildDeSitter.SchwarzschildDeSitterSpacetime.metricFnHalfDeriv]
  field_simp [hr]
  ring

/-- Time-symmetric curved Schwarzschild spatial slice (`K = 0`, `Λ = 0`) solves
the derived nonlinear Hamiltonian constraint identically. -/
lemma schwarzschild_spatial_hamiltonian_zero (M : ℝ) (x : SpaceChart) (hr : x 0 ≠ 0)
    (hf : (schwarzschildSpacetime M).metricFn (x 0) ≠ 0) (hsin : Real.sin (x 1) ≠ 0) :
    hamiltonianConstraintOf (sdsSpatialMetric M 0) (sdsSpatialMetricInv M 0)
      (fun _ => 0) x = 0 := by
  have hf0 : (sdsSpacetime M 0).metricFn (x 0) ≠ 0 := by
    rwa [SchwarzschildDeSitter.SchwarzschildDeSitterSpacetime.metricFn_zero_lambda]
  have hS := spatialScalarCurvOf_sdsSpatial M 0 x hr hf0 hsin
  simp [hamiltonianConstraintOf, hS]

/-- Flat FLRW initial data `(h_{ij} = a₀² δ_{ij}, K_{ij} = H a₀² δ_{ij})`
satisfy the derived momentum constraint identically and yield Hamiltonian
value `6 H²` (vanishing when `3 H² = Λ`).  The homogeneous and isotropic ADM
data are the flat case of [ref: Gourgoulhon2012, Ch. 4]. -/
lemma flrw_initial_constraints (a₀ H : ℝ) (ha : a₀ ≠ 0) (x : SpaceChart) :
    hamiltonianConstraintOf (fun _ => a₀ ^ 2 • (1 : Tensor2 3))
        (fun _ => (a₀ ^ 2)⁻¹ • (1 : Tensor2 3))
        (fun _ => (H * a₀ ^ 2) • (1 : Tensor2 3)) x = 6 * H ^ 2 ∧
      ∀ i : Fin 3, momentumConstraintOf (fun _ => (a₀ ^ 2)⁻¹ • (1 : Tensor2 3))
        (fun _ => (H * a₀ ^ 2) • (1 : Tensor2 3)) x i = 0 := by
  have hS : spatialScalarCurvOf (fun _ => a₀ ^ 2 • (1 : Tensor2 3))
      (fun _ => (a₀ ^ 2)⁻¹ • (1 : Tensor2 3)) x = 0 :=
    ricciScalar_const _ _ (a₀ ^ 2 • (1 : Tensor2 3)) (fun _ => rfl) x
  constructor
  · simp [hamiltonianConstraintOf, hS, Fin.sum_univ_three]
    field_simp [ha]
    ring
  · intro i
    simp [momentumConstraintOf, CoordinateCurvature.coordDeriv_const]

/-- The extrinsic curvature of a flat FLRW slice read off from the metric,
`K_{ij} = -½ ∂ₜ h_{ij} = -a a' δ_{ij}`, as a field on the slice. -/
noncomputable def flrwSpatialExtrinsicCurvature (a a' : ℝ) : SpaceChart → Tensor2 3 :=
  fun _ i j => -(a * a') * (if i = j then 1 else 0)

/-- **The extrinsic curvature of the FLRW slices satisfies the ADM
constraints**: with `h_{ij} = a² δ_{ij}` and `K_{ij} = -a a' δ_{ij}`, the
momentum constraint vanishes identically and the Hamiltonian constraint equals
`6 (a'/a)²`.  This ties the second fundamental form read off from the metric to
the constraint equations; `3 (a'/a)² = Λ` is exactly the vanishing of the full
Hamiltonian constraint in the presence of `Λ`. -/
lemma flrw_extrinsicCurvature_constraints (a a' : ℝ) (ha : a ≠ 0) (x : SpaceChart) :
    hamiltonianConstraintOf (fun _ => a ^ 2 • (1 : Tensor2 3))
        (fun _ => (a ^ 2)⁻¹ • (1 : Tensor2 3))
        (flrwSpatialExtrinsicCurvature a a') x = 6 * (a' / a) ^ 2 ∧
      ∀ i : Fin 3, momentumConstraintOf (fun _ => (a ^ 2)⁻¹ • (1 : Tensor2 3))
        (flrwSpatialExtrinsicCurvature a a') x i = 0 := by
  have hK : flrwSpatialExtrinsicCurvature a a' =
      fun _ => (-(a' / a) * a ^ 2) • (1 : Tensor2 3) := by
    funext y i j
    simp only [flrwSpatialExtrinsicCurvature]
    rw [Matrix.smul_apply]
    simp only [Matrix.one_apply]
    field_simp [ha]
    ring
  rw [hK]
  have h := flrw_initial_constraints a (-(a' / a)) ha x
  refine ⟨?_, h.2⟩
  rw [h.1]
  ring

/-! ## D. Curved FLRW-type slicings -/

/-- Slice metric of an isotropic FLRW-type slicing, `h_{ij} = (a ψ)² δ_{ij}`.
`ψ = 1` is flat FLRW; `ψ² = (1 + k r²/4)⁻²` is a slicing of spatial curvature
`k` in isotropic coordinates. -/
noncomputable def flrwIsotropicSliceMetric (a : ℝ) (ψ : SpaceChart → ℝ) :
    SpaceChart → Tensor2 3 :=
  fun x => (a * ψ x) ^ 2 • (1 : Tensor2 3)

/-- Inverse of `flrwIsotropicSliceMetric`, written out so that the constraint
operators can use it directly. -/
noncomputable def flrwIsotropicSliceMetricInv (a : ℝ) (ψ : SpaceChart → ℝ) :
    SpaceChart → Tensor2 3 :=
  fun x => ((a * ψ x) ^ 2)⁻¹ • (1 : Tensor2 3)

/-- Extrinsic curvature of an isotropic FLRW-type slicing read off from the
metric with unit lapse and zero shift, `K_{ij} = -½ ∂ₜ h_{ij} = -(a'/a) h_{ij}`.
The conformal factor is inherited from the slice metric, so this covers curved
slicings as well as flat ones. -/
noncomputable def flrwIsotropicExtrinsicCurvature (a a' : ℝ) (ψ : SpaceChart → ℝ) :
    SpaceChart → Tensor2 3 :=
  fun x => (-(a' / a) * (a * ψ x) ^ 2) • (1 : Tensor2 3)

/-- **The kinetic part of the ADM data is curvature-blind.**  For the
isotropic data `h_{ij} = (a ψ)² δ_{ij}` and `K_{ij} = -(a'/a) h_{ij}`, the
momentum constraint vanishes identically and the Hamiltonian constraint value
is `³R + 6 (a'/a)²`.  The derivative terms drop out because `K^i_j` is the
spatially constant `-(a'/a) δ^i_j`; the only place the choice of conformal
factor, and hence the spatial curvature, enters is `³R`.  With `ψ = 1` this
recovers `flrw_extrinsicCurvature_constraints`. -/
lemma flrwIsotropic_constraints (a a' : ℝ) (ψ : SpaceChart → ℝ) (ha : a ≠ 0)
    (hψ : ∀ x, ψ x ≠ 0) (x : SpaceChart) :
    hamiltonianConstraintOf (flrwIsotropicSliceMetric a ψ)
        (flrwIsotropicSliceMetricInv a ψ)
        (flrwIsotropicExtrinsicCurvature a a' ψ) x
        = spatialScalarCurvOf (flrwIsotropicSliceMetric a ψ)
            (flrwIsotropicSliceMetricInv a ψ) x + 6 * (a' / a) ^ 2 ∧
      ∀ i : Fin 3, momentumConstraintOf (flrwIsotropicSliceMetricInv a ψ)
        (flrwIsotropicExtrinsicCurvature a a' ψ) x i = 0 := by
  have hs : ∀ y, (a * ψ y) ^ 2 ≠ 0 := fun y =>
    pow_ne_zero 2 (mul_ne_zero ha (hψ y))
  have hterm : ∀ y : SpaceChart,
      ((a * ψ y) ^ 2)⁻¹ * (a' / a * (a * ψ y) ^ 2) = a' / a := by
    intro y
    rw [mul_comm (((a * ψ y) ^ 2)⁻¹) (a' / a * (a * ψ y) ^ 2), mul_assoc,
      mul_inv_cancel₀ (hs y), mul_one]
  have htr : (∑ i : Fin 3, ∑ j : Fin 3,
      flrwIsotropicSliceMetricInv a ψ x i j
        * flrwIsotropicExtrinsicCurvature a a' ψ x i j) = 3 * (-(a' / a)) := by
    simp only [flrwIsotropicSliceMetricInv, flrwIsotropicExtrinsicCurvature,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_eq_single i ?_ ?_)]
    · simp [hterm]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsq : (∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
      flrwIsotropicSliceMetricInv a ψ x i p
        * flrwIsotropicSliceMetricInv a ψ x j q
        * flrwIsotropicExtrinsicCurvature a a' ψ x i j
        * flrwIsotropicExtrinsicCurvature a a' ψ x p q)
        = 3 * (-(a' / a)) ^ 2 := by
    simp only [flrwIsotropicSliceMetricInv, flrwIsotropicExtrinsicCurvature,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp
    field_simp [ha, hψ x]
  constructor
  · simp only [hamiltonianConstraintOf, htr, hsq]
    ring_nf
  · intro i
    have hmix : ∀ j k : Fin 3,
        (fun y : SpaceChart => flrwIsotropicSliceMetricInv a ψ y j k
          * flrwIsotropicExtrinsicCurvature a a' ψ y i k)
          = fun _ => (-(a' / a)) * (if j = k then 1 else 0)
              * (if i = k then 1 else 0) := by
      intro j k
      funext y
      simp only [flrwIsotropicSliceMetricInv, flrwIsotropicExtrinsicCurvature,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hjk : j = k <;> by_cases hik : i = k <;>
        simp [hjk, hik, hterm]
    have htr2 : (fun y : SpaceChart => ∑ j : Fin 3, ∑ k : Fin 3,
        flrwIsotropicSliceMetricInv a ψ y j k
          * flrwIsotropicExtrinsicCurvature a a' ψ y j k)
        = fun _ => 3 * (-(a' / a)) := by
      funext y
      simp only [flrwIsotropicSliceMetricInv, flrwIsotropicExtrinsicCurvature,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_eq_single j ?_ ?_)]
      · simp [hterm]
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hzero : ∀ j k : Fin 3, CoordinateCurvature.coordDeriv j
        (fun y => flrwIsotropicSliceMetricInv a ψ y j k
          * flrwIsotropicExtrinsicCurvature a a' ψ y i k) x = 0 := by
      intro j k
      rw [hmix j k]
      exact CoordinateCurvature.coordDeriv_const j _ x
    simp only [momentumConstraintOf]
    rw [Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => hzero j k)), htr2]
    simp [CoordinateCurvature.coordDeriv_const]

/-- Isotropic conformal factor of a spatially curved FLRW slicing,
`ψ(x) = (1 + k |x|²/4)⁻¹` with `|x|² = x₀² + x₁² + x₂²`.  The slice metric
`(a ψ)² δ` is the spatial metric of curvature `k` in isotropic coordinates. -/
noncomputable def flrwIsotropicConformalFactor (k : ℝ) (x : SpaceChart) : ℝ :=
  (1 + k * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 4)⁻¹

/-- The extrinsic-curvature data of a spatially curved FLRW slicing: the
momentum constraint vanishes and the Hamiltonian value is `³R + 6 (a'/a)²`.
The curvature `k` enters only through `³R`; the kinetic term is the same as in
the flat case. -/
lemma flrwCurved_extrinsicCurvature_constraints (a a' k : ℝ) (ha : a ≠ 0)
    (hk : ∀ y : SpaceChart, 1 + k * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / 4 ≠ 0)
    (x : SpaceChart) :
    hamiltonianConstraintOf
        (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k))
        (flrwIsotropicExtrinsicCurvature a a' (flrwIsotropicConformalFactor k)) x
        = spatialScalarCurvOf
            (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
            (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) x
          + 6 * (a' / a) ^ 2 ∧
      ∀ i : Fin 3, momentumConstraintOf
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k))
        (flrwIsotropicExtrinsicCurvature a a' (flrwIsotropicConformalFactor k)) x i = 0 :=
  flrwIsotropic_constraints a a' (flrwIsotropicConformalFactor k) ha
    (fun y => inv_ne_zero (hk y)) x
/-- The radial conformal function `s(x) = 1 + k |x|²/4` of an isotropic slicing. -/
noncomputable def flrwIsoS (k : ℝ) (x : SpaceChart) : ℝ :=
  1 + k * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 4

lemma flrwIsotropicConformalFactor_eq_inv (k : ℝ) :
    flrwIsotropicConformalFactor k = fun x : SpaceChart => (flrwIsoS k x)⁻¹ := rfl

/-- Along a coordinate line the radial function is a quadratic in the step from `x`. -/
lemma flrwIsoS_update_eq (k : ℝ) (t : Fin 3) (x : SpaceChart) (s : ℝ) :
    flrwIsoS k (Function.update x t s) =
      flrwIsoS k x + (k * x t / 2) * (s - x t) + (k / 4) * (s - x t) ^ 2 := by
  fin_cases t <;> simp [flrwIsoS, Function.update] <;> ring_nf

lemma hasDerivAt_flrwIsoS_slice (k : ℝ) (t : Fin 3) (x : SpaceChart) :
    HasDerivAt (fun s : ℝ => flrwIsoS k (Function.update x t s)) (k * x t / 2) (x t) := by
  have hfun : (fun s : ℝ => flrwIsoS k (Function.update x t s))
      = fun s => flrwIsoS k x + (k * x t / 2) * (s - x t) + (k / 4) * (s - x t) ^ 2 := by
    funext s
    exact flrwIsoS_update_eq k t x s
  rw [hfun]
  have hb : HasDerivAt (fun s : ℝ => s - x t) 1 (x t) :=
    (hasDerivAt_id (x t)).sub_const (x t)
  have hq : HasDerivAt (fun s : ℝ => (s - x t) ^ 2) (2 * (x t - x t)) (x t) := by
    convert hb.pow 2 using 1
    norm_num
  have h := ((hb.const_mul (k * x t / 2)).const_add (flrwIsoS k x)).add
    (hq.const_mul (k / 4))
  convert h using 1
  ring_nf

lemma coordDeriv_flrwIsoS (k : ℝ) (t : Fin 3) (x : SpaceChart) :
    CoordinateCurvature.coordDeriv t (fun y => flrwIsoS k y) x = k * x t / 2 :=
  CoordinateCurvature.coordDeriv_of_hasDerivAt t (hasDerivAt_flrwIsoS_slice k t x)

lemma coordDeriv_flrwIsotropicConformalFactor (k : ℝ) (t : Fin 3) (x : SpaceChart)
    (hs : flrwIsoS k x ≠ 0) :
    CoordinateCurvature.coordDeriv t (fun y => flrwIsotropicConformalFactor k y) x =
      -(k * x t) / (2 * flrwIsoS k x ^ 2) := by
  have hslice : (fun s : ℝ => flrwIsotropicConformalFactor k (Function.update x t s))
      = fun s => (flrwIsoS k (Function.update x t s))⁻¹ := by
    funext s; rfl
  refine CoordinateCurvature.coordDeriv_of_hasDerivAt t ?_
  rw [hslice]
  have hs' : flrwIsoS k (Function.update x t (x t)) ≠ 0 := by
    rw [Function.update_eq_self]; exact hs
  have h := (hasDerivAt_flrwIsoS_slice k t x).inv hs'
  rw [Function.update_eq_self] at h
  convert h using 1
  ring_nf

lemma coordDeriv_flrwIsoScaleSq (a k : ℝ) (m : Fin 3) (x : SpaceChart)
    (hs : flrwIsoS k x ≠ 0) :
    CoordinateCurvature.coordDeriv m
        (fun y => (a * flrwIsotropicConformalFactor k y) ^ 2) x
      = -(a ^ 2 * k * x m) / (flrwIsoS k x) ^ 3 := by
  have hslice :
      (fun s : ℝ => (a * flrwIsotropicConformalFactor k (Function.update x m s)) ^ 2)
        = fun s => (a * (flrwIsoS k (Function.update x m s))⁻¹) ^ 2 := by
    funext s; rfl
  refine CoordinateCurvature.coordDeriv_of_hasDerivAt m ?_
  rw [hslice]
  have hs' : flrwIsoS k (Function.update x m (x m)) ≠ 0 := by
    rw [Function.update_eq_self]; exact hs
  have h1 := (hasDerivAt_flrwIsoS_slice k m x).inv hs'
  have h2 := (h1.const_mul a).pow 2
  convert h2 using 1
  simp [Function.update_eq_self]
  field_simp [hs]

lemma coordDeriv_flrwIsoSliceMetric (a k : ℝ) (m i j : Fin 3) (x : SpaceChart)
    (hs : flrwIsoS k x ≠ 0) :
    CoordinateCurvature.coordDeriv m
        (fun y => flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k) y i j) x =
      (if i = j then 1 else 0) * (-(a ^ 2 * k * x m) / (flrwIsoS k x) ^ 3) := by
  have hfun : (fun y => flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k) y i j)
      = fun y => (if i = j then 1 else 0) * (a * flrwIsotropicConformalFactor k y) ^ 2 := by
    funext y
    simp only [flrwIsotropicSliceMetric, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [hfun, CoordinateCurvature.coordDeriv_const_mul,
    coordDeriv_flrwIsoScaleSq a k m x hs]

lemma coordDeriv_mul_const {n : ℕ} (μ : Fin n) (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    CoordinateCurvature.coordDeriv μ (fun y => f y * c) x =
      CoordinateCurvature.coordDeriv μ f x * c := by
  rw [CoordinateCurvature.coordDeriv_congr μ x (fun y => by rw [mul_comm])]
  rw [CoordinateCurvature.coordDeriv_const_mul]
  ring

/-- Derivative of one component of the isotropic slice metric, in the shape in which
`christoffel` produces it. -/
lemma coordDeriv_flrwIsoSliceMetric_raw (a k : ℝ) (m i j : Fin 3) (x : SpaceChart)
    (hs : flrwIsoS k x ≠ 0) :
    CoordinateCurvature.coordDeriv m
        (fun y => (a * flrwIsotropicConformalFactor k y) ^ 2 *
          (if i = j then 1 else 0)) x =
      (if i = j then 1 else 0) * (-(a ^ 2 * k * x m) / (flrwIsoS k x) ^ 3) := by
  rw [coordDeriv_mul_const, coordDeriv_flrwIsoScaleSq a k m x hs]
  ring

/-- The vector field `A^l_{ij}(x) = δ^l_i x_j + δ^l_j x_i - δ_{ij} x^l` entering the
isotropic Christoffel symbols. -/
noncomputable def flrwIsoA (x : SpaceChart) (l i j : Fin 3) : ℝ :=
  (if l = i then x j else 0) + (if l = j then x i else 0) - (if i = j then x l else 0)

/-- The constant derivative `∂_t A^l_{ij} = δ^l_i δ_{tj} + δ^l_j δ_{ti} - δ_{ij} δ_{tl}`. -/
noncomputable def flrwIsoAd (t l i j : Fin 3) : ℝ :=
  (if l = i then (if t = j then 1 else 0) else 0) +
    (if l = j then (if t = i then 1 else 0) else 0) -
      (if i = j then (if t = l then 1 else 0) else 0)

/-- Closed-form Christoffel symbols of the isotropic conformal slice
`h_{ij} = (a ψ)² δ_{ij}`, `ψ = s⁻¹`. -/
noncomputable def flrwIsoChristoffel (k : ℝ) (x : SpaceChart) (l i j : Fin 3) : ℝ :=
  -(k / (2 * flrwIsoS k x)) * flrwIsoA x l i j

lemma christoffel_flrwIso (a k : ℝ) (ha : a ≠ 0) (x : SpaceChart)
    (hs : flrwIsoS k x ≠ 0) (l i j : Fin 3) :
    GeneralRelativity.Metrics.christoffel
        (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) x l i j =
      flrwIsoChristoffel k x l i j := by
  have hdiag : ∀ l' : Fin 3, l' ≠ l →
      flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k) x l l' = 0 := by
    intro l' hl'
    simp [flrwIsotropicSliceMetricInv, Matrix.smul_apply, Ne.symm hl']
  rw [GeneralRelativity.Metrics.christoffel_diag _ _ x l i j hdiag]
  simp only [flrwIsotropicSliceMetric, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [coordDeriv_flrwIsoSliceMetric_raw a k i j l x hs,
    coordDeriv_flrwIsoSliceMetric_raw a k j i l x hs,
    coordDeriv_flrwIsoSliceMetric_raw a k l i j x hs]
  simp only [flrwIsotropicSliceMetricInv, flrwIsotropicConformalFactor_eq_inv,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [flrwIsoChristoffel, flrwIsoA] <;> field_simp [ha, hs]

lemma coordDeriv_flrwIsoA (x : SpaceChart) (t l i j : Fin 3) :
    CoordinateCurvature.coordDeriv t (fun y => flrwIsoA y l i j) x = flrwIsoAd t l i j := by
  rw [CoordinateCurvature.coordDeriv_eq_deriv_update]
  have hslice : (fun u : ℝ => flrwIsoA (Function.update x t u) l i j)
      = fun u => flrwIsoA x l i j + flrwIsoAd t l i j * (u - x t) := by
    funext u
    fin_cases t <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [flrwIsoA, flrwIsoAd, Function.update] <;> ring
  rw [hslice]
  have hb : HasDerivAt (fun u : ℝ => u - x t) 1 (x t) := (hasDerivAt_id (x t)).sub_const (x t)
  have h := (hb.const_mul (flrwIsoAd t l i j)).const_add (flrwIsoA x l i j)
  rw [h.deriv]
  ring

lemma coordDeriv_flrwIsoS_inv (k : ℝ) (t : Fin 3) (x : SpaceChart) (hs : flrwIsoS k x ≠ 0) :
    CoordinateCurvature.coordDeriv t (fun y => (flrwIsoS k y)⁻¹) x =
      -(k * x t) / (2 * flrwIsoS k x ^ 2) :=
  coordDeriv_flrwIsotropicConformalFactor k t x hs

lemma coordDeriv_flrwIsoChristoffel (k : ℝ) (t l i j : Fin 3) (x : SpaceChart)
    (hs : flrwIsoS k x ≠ 0) :
    CoordinateCurvature.coordDeriv t (fun y => flrwIsoChristoffel k y l i j) x =
      -(k / 2) * (-(k * x t) / (2 * flrwIsoS k x ^ 2) * flrwIsoA x l i j +
        (flrwIsoS k x)⁻¹ * flrwIsoAd t l i j) := by
  have hfun : (fun y => flrwIsoChristoffel k y l i j)
      = fun y => (-(k / 2)) * ((flrwIsoS k y)⁻¹ * flrwIsoA y l i j) := by
    funext y; simp only [flrwIsoChristoffel]; ring
  rw [hfun, CoordinateCurvature.coordDeriv_const_mul]
  have hdiff1 : DifferentiableAt ℝ
      (fun u : ℝ => (flrwIsoS k (Function.update x t u))⁻¹) (x t) := by
    have hd : DifferentiableAt ℝ (fun u : ℝ => flrwIsoS k (Function.update x t u)) (x t) :=
      (hasDerivAt_flrwIsoS_slice k t x).differentiableAt
    have hne : flrwIsoS k (Function.update x t (x t)) ≠ 0 := by
      rw [Function.update_eq_self]; exact hs
    exact hd.inv hne
  have heqA : (fun u : ℝ => flrwIsoA (Function.update x t u) l i j)
      = fun u => flrwIsoA x l i j + flrwIsoAd t l i j * (u - x t) := by
    funext u
    fin_cases t <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [flrwIsoA, flrwIsoAd, Function.update] <;> ring
  have hdiff2 : DifferentiableAt ℝ (fun u : ℝ => flrwIsoA (Function.update x t u) l i j) (x t) := by
    have hb : HasDerivAt (fun u : ℝ => u - x t) 1 (x t) := (hasDerivAt_id (x t)).sub_const (x t)
    have h := (hb.const_mul (flrwIsoAd t l i j)).const_add (flrwIsoA x l i j)
    rw [heqA]
    exact h.differentiableAt
  rw [CoordinateCurvature.coordDeriv_mul (μ := t) (f := fun y => (flrwIsoS k y)⁻¹)
    (g := fun y => flrwIsoA y l i j) x hdiff1 hdiff2]
  rw [coordDeriv_flrwIsoS_inv k t x hs, coordDeriv_flrwIsoA x t l i j]

/-- The Christoffel symbols of the isotropic slice as a field, for use in the curvature
tensor. -/
lemma christoffel_flrwIso_fun (a k : ℝ) (ha : a ≠ 0) (hk : ∀ y : SpaceChart, flrwIsoS k y ≠ 0)
    (l i j : Fin 3) :
    (fun y => GeneralRelativity.Metrics.christoffel
        (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) y l i j) =
      fun y => flrwIsoChristoffel k y l i j := by
  funext y
  exact christoffel_flrwIso a k ha y (hk y) l i j

lemma coordDeriv_christoffel_flrwIso (a k : ℝ) (ha : a ≠ 0)
    (hk : ∀ y : SpaceChart, flrwIsoS k y ≠ 0) (t : Fin 3) (l i j : Fin 3) (x : SpaceChart) :
    CoordinateCurvature.coordDeriv t (fun y => GeneralRelativity.Metrics.christoffel
        (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) y l i j) x =
      -(k / 2) * (-(k * x t) / (2 * flrwIsoS k x ^ 2) * flrwIsoA x l i j +
        (flrwIsoS k x)⁻¹ * flrwIsoAd t l i j) := by
  rw [CoordinateCurvature.coordDeriv_congr t x (fun y => christoffel_flrwIso a k ha y (hk y) l i j)]
  exact coordDeriv_flrwIsoChristoffel k t l i j x (hk x)

/-- **The Ricci tensor of the isotropic conformal slice is `2k/s²` on the diagonal and
vanishes off it.** -/
lemma ricciTensor_flrwIso (a k : ℝ) (ha : a ≠ 0) (hk : ∀ y : SpaceChart, flrwIsoS k y ≠ 0)
    (x : SpaceChart) (i j : Fin 3) :
    GeneralRelativity.Tensors.Ricci.ricciTensor
        (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) x i j =
      if i = j then 2 * k / flrwIsoS k x ^ 2 else 0 := by
  have hdG : ∀ (μ : Fin 3) (ρ σ ν : Fin 3),
      CoordinateCurvature.coordDeriv μ (fun y => GeneralRelativity.Metrics.christoffel
        (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) y ρ σ ν) x =
        -(k / 2) * (-(k * x μ) / (2 * flrwIsoS k x ^ 2) * flrwIsoA x ρ σ ν +
          (flrwIsoS k x)⁻¹ * flrwIsoAd μ ρ σ ν) :=
    fun μ ρ σ ν => coordDeriv_christoffel_flrwIso a k ha hk μ ρ σ ν x
  have hG : ∀ (l i j : Fin 3),
      GeneralRelativity.Metrics.christoffel
        (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) x l i j =
        flrwIsoChristoffel k x l i j :=
    fun l i j => christoffel_flrwIso a k ha x (hk x) l i j
  simp only [GeneralRelativity.Tensors.Ricci.ricciTensor, GeneralRelativity.Tensors.Riemann.riemann,
    Fin.sum_univ_three, hdG, hG, flrwIsoChristoffel, flrwIsoA, flrwIsoAd]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [ha, hk x] <;>
    simp only [flrwIsoS] <;> ring

/-- **Spatial scalar curvature of the isotropic slicing of curvature `k`**: `³R = 6k/a²`. -/
lemma spatialScalarCurvOf_flrwIsotropic (a k : ℝ) (ha : a ≠ 0)
    (hk : ∀ y : SpaceChart, flrwIsoS k y ≠ 0) (x : SpaceChart) :
    spatialScalarCurvOf (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) x = 6 * k / a ^ 2 := by
  have h : ∀ i j : Fin 3,
      GeneralRelativity.Tensors.Ricci.ricciTensor
        (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k)) x i j =
        if i = j then 2 * k / flrwIsoS k x ^ 2 else 0 :=
    fun i j => ricciTensor_flrwIso a k ha hk x i j
  simp only [spatialScalarCurvOf, GeneralRelativity.Tensors.Ricci.ricciScalar, Fin.sum_univ_three,
    h, flrwIsotropicSliceMetricInv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [flrwIsotropicConformalFactor_eq_inv]
  simp
  field_simp [ha, hk x]
  ring



/-- **Hamiltonian constraint value of the curved FLRW data**, with the spatial scalar
curvature `³R = 6k/a²` substituted: `³R + 6 (a'/a)² = 6 (k/a² + (a'/a)²)`. -/
lemma flrwCurved_hamiltonian_value (a a' k : ℝ) (ha : a ≠ 0)
    (hk : ∀ y : SpaceChart, flrwIsoS k y ≠ 0) (x : SpaceChart) :
    hamiltonianConstraintOf (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k))
        (flrwIsotropicExtrinsicCurvature a a' (flrwIsotropicConformalFactor k)) x
      = 6 * (k / a ^ 2 + (a' / a) ^ 2) := by
  rw [(flrwCurved_extrinsicCurvature_constraints a a' k ha
    (fun y => by simpa [flrwIsoS] using hk y) x).1, spatialScalarCurvOf_flrwIsotropic a k ha hk x]
  ring

/-- **The curved FLRW slice satisfies both ADM constraints** once the Hamiltonian data
condition `3 ((a')² + k) = Λ a²` holds: the momentum constraint vanishes and the
Hamiltonian constraint takes the value `2Λ`.  The symbolic `³R` left open in
`flrwCurved_extrinsicCurvature_constraints` is now `6k/a²`. -/
lemma flrwCurved_constraints (a a' k Λ : ℝ) (ha : a ≠ 0)
    (hk : ∀ y : SpaceChart, flrwIsoS k y ≠ 0) (x : SpaceChart)
    (hHam : 3 * (a' ^ 2 + k) = Λ * a ^ 2) :
    hamiltonianConstraintOf (flrwIsotropicSliceMetric a (flrwIsotropicConformalFactor k))
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k))
        (flrwIsotropicExtrinsicCurvature a a' (flrwIsotropicConformalFactor k)) x = 2 * Λ ∧
      ∀ i : Fin 3, momentumConstraintOf
        (flrwIsotropicSliceMetricInv a (flrwIsotropicConformalFactor k))
        (flrwIsotropicExtrinsicCurvature a a' (flrwIsotropicConformalFactor k)) x i = 0 := by
  constructor
  · rw [flrwCurved_hamiltonian_value a a' k ha hk x]
    have h2 : 6 * (k / a ^ 2 + (a' / a) ^ 2) = 2 * Λ := by
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      field_simp
      linarith
    rw [h2]
  · exact (flrwCurved_extrinsicCurvature_constraints a a' k ha
      (fun y => by simpa [flrwIsoS] using hk y) x).2


end GeneralRelativity.InitialData
