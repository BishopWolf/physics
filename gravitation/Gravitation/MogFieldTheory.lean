/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# MOG / STVG as a field theory: action and field equations

## i. Overview

This module states the gravitational sector of Moffat's scalar-tensor-vector
gravity at a point - the Einstein term, the Proca mass term and the scalar
potential - together with the Proca field equation for the massive vector.  The
Yukawa-enhanced potential is already formalised in the vendored MOG module; this
adds the V1 layer of the alternatives programme.

The vector and scalar stress-energy are supplied as data, so the modified
Einstein equation is stated as a residual rather than derived, and no
post-Newtonian or stability statement is made.

## ii. Key results

- `stvgActionDensity` : the gravitational action density at a point.
- `procaResidual` : the Proca equation `div B + mu^2 phi = 0` in one component.
- `procaResidual_mu_zero_eq_zero_iff` : at zero mass it is the Maxwell equation.
- `mogEinsteinResidual` : one component of the modified Einstein equation.
- `IsMogSolution` : both field equations hold at a point.
- `procaLagrangian1D`, `procaEulerLagrange1D` : the one-dimensional Proca
  action density and its Euler–Lagrange residual.
- `procaEulerLagrange1D_eq`, `procaStationarity_iff` : the residual is the
  Proca residual, so the field equation is the stationarity condition.
- `procaLagrangian1D_deriv_phi`, `procaLagrangian1D_deriv_phi'`,
  `procaLagrangian1D_first_variation` : the partial derivatives and the first
  variation of the Proca Lagrangian.
- `procaFirstVariationIntegral`,
  `proca_first_variation_eq_neg_integral_residual` : the first-variation
  integral equals minus the integral of the Euler–Lagrange residual.
- `proca_first_variation_eq_zero_of_field_eq` : if the field equation holds, the
  first-variation integral vanishes, so the field equation is a stationarity
  condition.
- `proca_field_eq_of_first_variation_eq_zero` : the converse for `C^3` fields,
  the fundamental lemma of the calculus of variations for the Proca action.

## iii. Table of contents

- A. The action density
- B. The field equations
- C. The one-dimensional Proca variation
- D. The first-variation integral

## iv. References

* J. W. Moffat, *Scalar-tensor-vector gravity theory*, JCAP 03 (2006) 004,
  arXiv:gr-qc/0506021.
* J. W. Moffat, *A modified gravity and its consequences for the Solar System,
  astrophysics and cosmology*, Int. J. Mod. Phys. D 16 (2007) 2075,
  arXiv:gr-qc/0608074.
-/

@[expose] public section

namespace GeneralRelativity

/-! ## A. The action density -/

/-- The gravitational sector of the STVG action density at a point:
`R/(16 pi G) - B^2/4 + mu^2 phi^2/2 - V`, with `G` the running coupling, `B^2`
the squared field strength, `phi^2 = phi_mu phi^mu` and `V` the scalar
potential.  The matter coupling is not included. -/
noncomputable def stvgActionDensity (G R B2 phiSq mu V : ℝ) : ℝ :=
  R / (16 * Real.pi * G) - B2 / 4 + mu ^ 2 * phiSq / 2 - V

/-! ## B. The field equations -/

/-- The Proca field equation `div B + mu^2 phi = 0` in one frame component,
with the divergence of the field strength and the vector component supplied. -/
noncomputable def procaResidual (divB mu phiComp : ℝ) : ℝ :=
  divB + mu ^ 2 * phiComp

/-- At zero mass the Proca equation is the Maxwell equation `div B = 0`. -/
lemma procaResidual_mu_zero_eq_zero_iff (divB phiComp : ℝ) :
    procaResidual divB 0 phiComp = 0 ↔ divB = 0 := by
  simp [procaResidual]

/-- One component of the modified Einstein equation
`G_{mu nu} = 8 pi G T_{mu nu}`, with the vector and scalar stress contributions
folded into `Ecouple`. -/
noncomputable def mogEinsteinResidual (G Ecouple T : ℝ) : ℝ :=
  Ecouple - 8 * Real.pi * G * T

/-- The modified Einstein equation holds exactly when the coupled Einstein
tensor equals `8 pi G` times the source. -/
lemma mogEinsteinResidual_eq_zero_iff (G Ecouple T : ℝ) :
    mogEinsteinResidual G Ecouple T = 0 ↔ Ecouple = 8 * Real.pi * G * T := by
  unfold mogEinsteinResidual
  constructor <;> intro h <;> linarith

/-- A point at which the STVG field equations hold. -/
structure IsMogSolution (G Ecouple T divB mu phiComp : ℝ) : Prop where
  /-- The modified Einstein equation holds. -/
  einstein_eq : mogEinsteinResidual G Ecouple T = 0
  /-- The Proca equation holds. -/
  proca_eq : procaResidual divB mu phiComp = 0

/-! ## C. The one-dimensional Proca variation -/

/-- The one-dimensional Proca (Klein–Gordon) Lagrangian density
`1/2 (phi')^2 - 1/2 mu^2 phi^2`, the shadow of the STVG Proca sector on a
single component. -/
noncomputable def procaLagrangian1D (mu phi phi' : ℝ) : ℝ :=
  1 / 2 * phi' ^ 2 - 1 / 2 * mu ^ 2 * phi ^ 2

/-- The Euler–Lagrange residual `d/dphi L - d/dx (d/dphi' L)` of the
one-dimensional Proca Lagrangian, `phi'' + mu^2 phi`. -/
noncomputable def procaEulerLagrange1D (mu phi phi'' : ℝ) : ℝ :=
  phi'' + mu ^ 2 * phi

/-- The one-dimensional Proca Euler–Lagrange residual is the Proca residual
with the divergence supplied by `phi''`. -/
lemma procaEulerLagrange1D_eq (mu phi phi'' : ℝ) :
    procaEulerLagrange1D mu phi phi'' = procaResidual phi'' mu phi := by
  simp [procaEulerLagrange1D, procaResidual]

/-- The one-dimensional Proca field equation holds exactly when the
Euler–Lagrange residual of the Proca action vanishes. -/
lemma procaStationarity_iff (mu phi phi'' : ℝ) :
    procaEulerLagrange1D mu phi phi'' = 0 ↔ procaResidual phi'' mu phi = 0 := by
  rw [procaEulerLagrange1D_eq]

/-- The partial derivative of the Proca Lagrangian with respect to the field is
`-mu^2 phi`. -/
lemma procaLagrangian1D_deriv_phi (mu phi phi' : ℝ) :
    deriv (fun p : ℝ => procaLagrangian1D mu p phi') phi = -mu ^ 2 * phi := by
  change deriv ((fun p : ℝ => (1 / 2) * phi' ^ 2) - (fun p => (1 / 2) * mu ^ 2 * p ^ 2)) phi = -mu ^ 2 * phi
  rw [deriv_sub (by fun_prop) (by fun_prop)]
  simp
  ring

/-- The partial derivative of the Proca Lagrangian with respect to the field
derivative is `phi'`. -/
lemma procaLagrangian1D_deriv_phi' (mu phi phi' : ℝ) :
    deriv (fun q : ℝ => procaLagrangian1D mu phi q) phi' = phi' := by
  change deriv ((fun q : ℝ => (1 / 2) * q ^ 2) - (fun _ => (1 / 2) * mu ^ 2 * phi ^ 2)) phi' = phi'
  rw [deriv_sub (by fun_prop) (by fun_prop)]
  simp

/-- The first variation of the Proca Lagrangian along a direction `(psi, psi')`
is `phi' psi' - mu^2 phi psi`. -/
lemma procaLagrangian1D_first_variation (mu phi phi' psi psi' : ℝ) :
    deriv (fun t : ℝ => procaLagrangian1D mu (phi + t * psi) (phi' + t * psi')) 0
      = phi' * psi' - mu ^ 2 * phi * psi := by
  change deriv ((fun t : ℝ => (1 / 2) * (phi' + t * psi') ^ 2) -
    (fun t => (1 / 2) * mu ^ 2 * (phi + t * psi) ^ 2)) 0 = phi' * psi' - mu ^ 2 * phi * psi
  rw [deriv_sub (by fun_prop) (by fun_prop)]
  simp
  ring

/-! ## D. The first-variation integral -/

/-- The first variation of the one-dimensional Proca action on an interval,
`∫ (phi' psi' - mu^2 phi psi)`. -/
noncomputable def procaFirstVariationIntegral (mu : ℝ) (φ φ' ψ ψ' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, (φ' x * ψ' x - mu ^ 2 * φ x * ψ x) ∂MeasureTheory.volume

/-- On an interval, with the test function vanishing at both endpoints, the
first variation of the Proca action is minus the integral of the Euler–Lagrange
residual against the test function. -/
theorem proca_first_variation_eq_neg_integral_residual
    (mu : ℝ) (φ φ' φ'' ψ ψ' : ℝ → ℝ) (a b : ℝ)
    (hφ' : ContinuousOn φ' (Set.uIcc a b)) (hψ : ContinuousOn ψ (Set.uIcc a b))
    (hφ'' : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt φ' (φ'' x) x)
    (hψ' : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt ψ (ψ' x) x)
    (hiφ'' : IntervalIntegrable φ'' MeasureTheory.volume a b)
    (hiψ' : IntervalIntegrable ψ' MeasureTheory.volume a b)
    (hiφψ : IntervalIntegrable (fun x => mu ^ 2 * φ x * ψ x) MeasureTheory.volume a b)
    (hiφ'ψ' : IntervalIntegrable (fun x => φ' x * ψ' x) MeasureTheory.volume a b)
    (hψa : ψ a = 0) (hψb : ψ b = 0) :
    procaFirstVariationIntegral mu φ φ' ψ ψ' a b =
      -∫ x in a..b, (φ'' x + mu ^ 2 * φ x) * ψ x ∂MeasureTheory.volume := by
  unfold procaFirstVariationIntegral
  rw [intervalIntegral.integral_sub hiφ'ψ' hiφψ]
  have hφ''ψ : IntervalIntegrable (fun x => φ'' x * ψ x) MeasureTheory.volume a b :=
    hiφ''.mul_continuousOn hψ
  have hIBP : (∫ x in a..b, φ' x * ψ' x ∂MeasureTheory.volume)
      = -∫ x in a..b, φ'' x * ψ x ∂MeasureTheory.volume := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ' hψ hφ'' hψ' hiφ'' hiψ', hψa, hψb]
    ring
  rw [hIBP]
  have hsplit : (∫ x in a..b, (φ'' x + mu ^ 2 * φ x) * ψ x ∂MeasureTheory.volume)
      = (∫ x in a..b, φ'' x * ψ x ∂MeasureTheory.volume) +
        (∫ x in a..b, mu ^ 2 * φ x * ψ x ∂MeasureTheory.volume) := by
    rw [← intervalIntegral.integral_add hφ''ψ hiφψ]
    exact intervalIntegral.integral_congr (fun x _ => by ring)
  rw [hsplit]
  ring

/-- If the one-dimensional Proca field equation holds throughout the interval,
the first variation of the Proca action vanishes for every test function that
vanishes at both endpoints: the field equation is a stationarity condition. -/
theorem proca_first_variation_eq_zero_of_field_eq
    (mu : ℝ) (φ φ' φ'' ψ ψ' : ℝ → ℝ) (a b : ℝ)
    (hφ' : ContinuousOn φ' (Set.uIcc a b)) (hψ : ContinuousOn ψ (Set.uIcc a b))
    (hφ'' : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt φ' (φ'' x) x)
    (hψ' : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt ψ (ψ' x) x)
    (hiφ'' : IntervalIntegrable φ'' MeasureTheory.volume a b)
    (hiψ' : IntervalIntegrable ψ' MeasureTheory.volume a b)
    (hiφψ : IntervalIntegrable (fun x => mu ^ 2 * φ x * ψ x) MeasureTheory.volume a b)
    (hiφ'ψ' : IntervalIntegrable (fun x => φ' x * ψ' x) MeasureTheory.volume a b)
    (hψa : ψ a = 0) (hψb : ψ b = 0)
    (hfield : ∀ x ∈ Set.uIcc a b, φ'' x + mu ^ 2 * φ x = 0) :
    procaFirstVariationIntegral mu φ φ' ψ ψ' a b = 0 := by
  rw [proca_first_variation_eq_neg_integral_residual mu φ φ' φ'' ψ ψ' a b
    hφ' hψ hφ'' hψ' hiφ'' hiψ' hiφψ hiφ'ψ' hψa hψb]
  have hz : (∫ x in a..b, (φ'' x + mu ^ 2 * φ x) * ψ x ∂MeasureTheory.volume) = 0 := by
    calc
      (∫ x in a..b, (φ'' x + mu ^ 2 * φ x) * ψ x ∂MeasureTheory.volume)
          = ∫ x in a..b, 0 ∂MeasureTheory.volume :=
        intervalIntegral.integral_congr (fun x hx => by rw [hfield x hx]; ring)
      _ = 0 := intervalIntegral.integral_zero
  rw [hz]
  ring

/-- Converse to `proca_first_variation_eq_zero_of_field_eq`: if the first
variation of the one-dimensional Proca action vanishes for every `C^1` test
function that vanishes at both endpoints, then the Proca field equation holds
in the interior.  The test function is `r * ((x - a) * (b - x))` with
`r = phi'' + mu^2 phi`, which is `C^1` when `phi` is `C^3`; this is the
fundamental lemma of the calculus of variations for the Proca action. -/
theorem proca_field_eq_of_first_variation_eq_zero
    (mu : ℝ) (φ φ' φ'' φ''' : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hφcont : ContinuousOn φ (Set.uIcc a b))
    (hφ' : ContinuousOn φ' (Set.uIcc a b))
    (hφ''cont : ContinuousOn φ'' (Set.uIcc a b))
    (hφ'''cont : ContinuousOn φ''' (Set.uIcc a b))
    (hφ'' : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt φ' (φ'' x) x)
    (hφ'deriv : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt φ (φ' x) x)
    (hφ''' : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt φ'' (φ''' x) x)
    (h : ∀ ψ ψ' : ℝ → ℝ, ContinuousOn ψ (Set.uIcc a b) →
        (∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt ψ (ψ' x) x) →
        IntervalIntegrable ψ' MeasureTheory.volume a b →
        IntervalIntegrable (fun x => mu ^ 2 * φ x * ψ x) MeasureTheory.volume a b →
        IntervalIntegrable (fun x => φ' x * ψ' x) MeasureTheory.volume a b →
        ψ a = 0 → ψ b = 0 →
        procaFirstVariationIntegral mu φ φ' ψ ψ' a b = 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) : φ'' x + mu ^ 2 * φ x = 0 := by
  by_contra hxr
  let r : ℝ → ℝ := fun y => φ'' y + mu ^ 2 * φ y
  let w : ℝ → ℝ := fun y => (y - a) * (b - y)
  let v : ℝ → ℝ := fun y => r y * w y
  let v' : ℝ → ℝ := fun y => (φ''' y + mu ^ 2 * φ' y) * w y + r y * (a + b - 2 * y)
  have hr : ContinuousOn r (Set.uIcc a b) :=
    hφ''cont.add (continuous_const.continuousOn.mul hφcont)
  have hw : ContinuousOn w (Set.uIcc a b) := by fun_prop
  have hv : ContinuousOn v (Set.uIcc a b) := hr.mul hw
  have hr' : ContinuousOn (fun y => φ''' y + mu ^ 2 * φ' y) (Set.uIcc a b) :=
    hφ'''cont.add (continuous_const.continuousOn.mul hφ')
  have hw' : ContinuousOn (fun y => a + b - 2 * y) (Set.uIcc a b) := by fun_prop
  have hv' : ContinuousOn v' (Set.uIcc a b) := (hr'.mul hw).add (hr.mul hw')
  have hva : v a = 0 := by simp [v, w]
  have hvb : v b = 0 := by simp [v, w]
  have hv'deriv : ∀ y ∈ Set.Ioo (min a b) (max a b), HasDerivAt v (v' y) y := by
    intro y hy
    have hr_deriv : HasDerivAt r (φ''' y + mu ^ 2 * φ' y) y := by
      unfold r
      exact (hφ''' y hy).add ((hφ'deriv y hy).const_mul (mu ^ 2))
    have hw_deriv : HasDerivAt w (a + b - 2 * y) y := by
      unfold w
      have h1 : HasDerivAt (fun z : ℝ => z - a) 1 y :=
        HasDerivAt.sub_const a (hasDerivAt_id (x := y))
      have h2 : HasDerivAt (fun z : ℝ => b - z) (-1) y :=
        HasDerivAt.const_sub b (hasDerivAt_id (x := y))
      convert (h1.mul h2) using 1; ring
    convert hr_deriv.mul hw_deriv using 1
  have hiφv : IntervalIntegrable (fun x => mu ^ 2 * φ x * v x) MeasureTheory.volume a b :=
    ((continuous_const.continuousOn.mul hφcont).mul hv).intervalIntegrable
  have hiφ'v' : IntervalIntegrable (fun x => φ' x * v' x) MeasureTheory.volume a b :=
    (hφ'.mul hv').intervalIntegrable
  have hint := h v v' hv hv'deriv hv'.intervalIntegrable hiφv hiφ'v' hva hvb
  have hneg := proca_first_variation_eq_neg_integral_residual mu φ φ' φ'' v v' a b
    hφ' hv hφ'' hv'deriv hφ''cont.intervalIntegrable hv'.intervalIntegrable hiφv hiφ'v' hva hvb
  rw [hneg] at hint
  have hint0 : (∫ y in a..b, r y * v y ∂MeasureTheory.volume) = 0 := neg_eq_zero.mp hint
  have hintw : (∫ y in a..b, r y ^ 2 * w y ∂MeasureTheory.volume) = 0 := by
    rw [← hint0]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [v]
    ring
  have hcont : ContinuousOn (fun y => r y ^ 2 * w y) (Set.uIcc a b) := (hr.pow 2).mul hw
  have hnonneg : ∀ y ∈ Set.Ioc a b, 0 ≤ r y ^ 2 * w y := by
    intro y hy
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hy.1.le) (sub_nonneg.mpr hy.2))
  have hrx : 0 < r x ^ 2 := by
    have hne : r x ≠ 0 := by
      intro hz
      apply hxr
      exact hz
    simpa [pow_two] using mul_self_pos.mpr hne
  have hwx : 0 < w x := by
    unfold w
    exact mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hxpos : 0 < r x ^ 2 * w x := mul_pos hrx hwx
  have hpos : 0 < ∫ y in a..b, r y ^ 2 * w y ∂MeasureTheory.volume :=
    intervalIntegral.integral_pos hab (by rwa [← Set.uIcc_of_le hab.le]) hnonneg
      ⟨x, ⟨hx.1.le, hx.2.le⟩, hxpos⟩
  exact (ne_of_gt hpos) hintw

end GeneralRelativity
