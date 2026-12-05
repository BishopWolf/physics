/-
# The interior of a constant-density sphere, as a single file

This file is a final artefact, not a library module: it is meant to be read and
checked on its own rather than used further. It therefore repeats whatever
definitions it needs instead of importing them from the library, and its only
import is the upstream Physlib package.

## What is proved here

The interior of a constant-density sphere of density `ρ` and radius `Ra` carries
the metric in areal coordinates `(t, r, θ, φ)`

`ds² = -A² dt² + dr²/(1 - r²/Rc²) + r² (dθ² + sin²θ dφ²)`,

`A = 3/2 cos χ_a - 1/2 √(1 - r²/Rc²)`, `sin χ_a = Ra/Rc`, `Rc² = Ra³/(2M)`,
equal to `3/(8πρ)`. This file establishes the metric and its inverse, proves
they are mutually inverse, computes the connection of the interior — the nine
nonvanishing symbols, the vanishing ones, the interchange of the lower indices
and the derivatives the contraction needs — and contracts it at the time-time,
radial and both angular index pairs, giving `R_tt`, `R_rr`, `R_θθ` and
`R_φφ = sin²θ R_θθ`, and at the six mixed ones, where it vanishes. It then
takes the trace `R = 6/Rc² - 3√a/(A Rc²)` and contracts `G = Ric - ½Rg` at
`(t,t)` and `(r,r)`, giving `G_tt = 3A²/Rc²` and
`G_rr = (√a/A - 1)/(Rc² a)`. Read through the Einstein equations those say
that the density is the constant `3/(8πRc²)` and that the pressure, which is
`(√a/A - 1)/(8πRc²)`, falls to zero at `r = Ra`. Finally the four equations are
put in the form `G_ij = 8πT_ij` against an explicit perfect-fluid stress-energy
tensor at rest in these coordinates, at all ten independent components: the
angular equation gives the same pressure as the radial one, which is hydrostatic
balance, and the six mixed equations have zero on both sides. The pressure also
satisfies `p' = -(ρ + p) A'/A`, the conservation equation of the fluid, proved
from the two functions rather than assumed of them. The pressure is positive
inside the sphere when the sphere is not too compact (`9(1 - Ra²/Rc²) > 1`),
decreases outward, and is `ρ(1 - A(0))/(3A(0))` at the centre. Last, the
stress-energy tensor is raised with the inverse metric and its coordinate
divergence built from the connection, and `∇_μ T^{μν}` is proved to vanish at
all four components: the radial one is hydrostatic balance again, the time one
is the absence of time dependence, and the two angular ones cancel between the
`θ`-derivative of `g^{φφ}` and the `Γ^φ_{θθ}` term. The Einstein tensor is
raised with the same inverse metric and satisfies `G^{ij} = 8πT^{ij}` at all
sixteen index pairs; because that identity holds on a neighbourhood of a regular
point rather than merely at it, the divergence of `G` inherits the vanishing of
the divergence of `T`, so the contracted Bianchi identity `∇_μ G^{μν} = 0` is
proved for the interior rather than assumed.

## A. The metric

### A.1. Components

-/

import Physlib

-- Some matrix entries need the closing `ring` and others are already closed,
-- so the combinator is conditional; the style linters read it as redundant.
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- Some of the vanishing components need only one of the two metric matrices,
-- others both; the linter cannot tell which.
set_option linter.unusedSimpArgs false
-- The six vanishing mixed components carry the hypothesis set of the
-- diagonal ones so they can be quoted uniformly, though some of them
-- never need the lapse hypotheses.
set_option linter.unusedVariables false
-- The mixed components close either in `simp` or in its `ring`; the
-- linter reads the conditional tail as dead code.
set_option linter.unreachableTactic false

noncomputable section

open Matrix

/-- The coefficient multiplying `dt` in the constant-density interior,
`3/2 cos χ_a - 1/2 √(1 - r²/Rc²)` with `sin χ_a = Ra/Rc`. -/
def lapseCoeff (Rc Ra r : ℝ) : ℝ :=
  3 / 2 * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2) - 1 / 2 * Real.sqrt (1 - r ^ 2 / Rc ^ 2)

/-- The interior metric of a constant-density sphere, evaluated at
`(t, r, θ, φ)`. The radius `Rc` is the Schwarzschild radius of the mass the
sphere would have if its density were continued to `r = Rc`, and `Ra` is the
areal radius of its surface. -/
def interiorMetric (Rc Ra _t r θ _φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-((lapseCoeff Rc Ra r) ^ 2), 0, 0, 0;
     0, (1 - r ^ 2 / Rc ^ 2)⁻¹, 0, 0;
     0, 0, r ^ 2, 0;
     0, 0, 0, r ^ 2 * Real.sin θ ^ 2]

/-- The inverse of `interiorMetric`. -/
def interiorMetricInv (Rc Ra _t r θ _φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ -(((lapseCoeff Rc Ra r) ^ 2)⁻¹), 0, 0, 0;
     0, 1 - r ^ 2 / Rc ^ 2, 0, 0;
     0, 0, (r ^ 2)⁻¹, 0;
     0, 0, 0, (r ^ 2 * Real.sin θ ^ 2)⁻¹]

/-! ### A.2. The two matrices are inverse to each other -/

/-- Away from the centre, off the axis, away from `r = Rc` and where the lapse
coefficient does not vanish, the inverse matrix really inverts the metric. -/
lemma interiorMetric_mul_inv (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hf : 1 - r ^ 2 / Rc ^ 2 ≠ 0)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    interiorMetric Rc Ra t r θ φ * interiorMetricInv Rc Ra t r θ φ = 1 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h3 : r ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  have hA2 : (lapseCoeff Rc Ra r) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hk : Rc ^ 2 - r ^ 2 ≠ 0 := by
    have hsplit : Rc ^ 2 * (1 - r ^ 2 / Rc ^ 2) = Rc ^ 2 - r ^ 2 := by
      field_simp
    rw [← hsplit]
    exact mul_ne_zero (pow_ne_zero 2 hRc) hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interiorMetric, interiorMetricInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hRc, hf, hr2, h3, hA2, hk]

/-- The same, with the two factors the other way round. -/
lemma interiorMetric_inv_mul (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hf : 1 - r ^ 2 / Rc ^ 2 ≠ 0)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    interiorMetricInv Rc Ra t r θ φ * interiorMetric Rc Ra t r θ φ = 1 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h3 : r ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  have hA2 : (lapseCoeff Rc Ra r) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hk : Rc ^ 2 - r ^ 2 ≠ 0 := by
    have hsplit : Rc ^ 2 * (1 - r ^ 2 / Rc ^ 2) = Rc ^ 2 - r ^ 2 := by
      field_simp
    rw [← hsplit]
    exact mul_ne_zero (pow_ne_zero 2 hRc) hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interiorMetric, interiorMetricInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hRc, hf, hr2, h3, hA2, hk]

/-! ## B. The radial factor

Every derivative below is taken in `r` alone, at fixed `t`, `θ`, `φ`. -/

/-- The factor `1 - r²/Rc²` that appears in the radial component of the metric
and in `lapseCoeff`. -/
def lapseSq (Rc r : ℝ) : ℝ := 1 - r ^ 2 / Rc ^ 2

/-- Its derivative in `r`. -/
lemma hasDerivAt_lapseSq (Rc r : ℝ) :
    HasDerivAt (lapseSq Rc) (-2 * r / Rc ^ 2) r := by
  have h : HasDerivAt (fun r : ℝ => r ^ 2 / Rc ^ 2) (2 * r / Rc ^ 2) r := by
    simpa using (hasDerivAt_pow 2 r).div_const (Rc ^ 2)
  have h' := (hasDerivAt_const (x := r) (c := (1 : ℝ))).sub h
  convert h' using 1
  · funext x
    simp [lapseSq, Pi.sub_apply]
  · ring

/-- The derivative of its reciprocal, wherever the factor does not vanish. -/
lemma hasDerivAt_inv_lapseSq (Rc r : ℝ) (hRc : Rc ≠ 0) (h : lapseSq Rc r ≠ 0) :
    HasDerivAt (fun r : ℝ => (lapseSq Rc r)⁻¹)
      (2 * r / (Rc ^ 2 * (lapseSq Rc r) ^ 2)) r := by
  have h' := (hasDerivAt_lapseSq Rc r).inv h
  convert h' using 1
  have hRc2 : Rc ^ 2 ≠ 0 := pow_ne_zero 2 hRc
  field_simp [lapseSq, hRc, hRc2, h]

/-- The square root of the radial factor is differentiable, with derivative
`-r/(Rc² √a)`. -/
lemma hasDerivAt_sqrt_lapseSq (Rc r : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    HasDerivAt (fun s : ℝ => Real.sqrt (lapseSq Rc s))
      (-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r))) r := by
  have hd := (hasDerivAt_lapseSq Rc r).sqrt (ne_of_gt h)
  convert hd using 1
  have hRc2 : Rc ^ 2 ≠ 0 := pow_ne_zero 2 hRc
  field_simp [hRc2]

/-- The lapse coefficient of the interior is differentiable; the derivative is
written in the form the subtraction of the two terms produces. -/
lemma hasDerivAt_lapseCoeff (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    HasDerivAt (lapseCoeff Rc Ra)
      ((0 : ℝ) - 1 / 2 * (-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r)))) r := by
  have hs := (hasDerivAt_sqrt_lapseSq Rc r hRc h).const_mul (1 / 2)
  have hc := (hasDerivAt_const (x := r)
    (c := 3 / 2 * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2))).sub hs
  have hfun : lapseCoeff Rc Ra
      = (fun _ : ℝ => 3 / 2 * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2))
        - fun y => 1 / 2 * Real.sqrt (lapseSq Rc y) := by
    funext x
    simp [lapseCoeff, lapseSq]
  rw [hfun]
  exact hc

/-- The square of the lapse coefficient differentiates to `2 A A'`. -/
lemma deriv_sq_lapseCoeff (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    deriv (fun s : ℝ => (lapseCoeff Rc Ra s) ^ 2) r
      = 2 * lapseCoeff Rc Ra r *
          ((0 : ℝ) - 1 / 2 * (-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r)))) := by
  have hd := (hasDerivAt_lapseCoeff Rc Ra r hRc h).pow 2
  convert hd.deriv
  simp

/-- The negative of the square of the lapse coefficient, which is the time-time
entry of the metric, has the corresponding negative derivative. -/
lemma deriv_neg_sq_lapseCoeff (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    deriv (fun s : ℝ => -((lapseCoeff Rc Ra s) ^ 2)) r
      = -(2 * lapseCoeff Rc Ra r *
          ((0 : ℝ) - 1 / 2 * (-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r))))) := by
  have hd := ((hasDerivAt_lapseCoeff Rc Ra r hRc h).pow 2).neg
  convert hd.deriv
  simp

/-! ### B.2. Derivatives of the metric components in `r`

These are the derivatives the Christoffel symbols that do not involve the
time-time coefficient use. -/

/-- The radial-radial component differentiates to `2r/(Rc² a²)`. -/
lemma deriv_metric_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (h : lapseSq Rc r ≠ 0) :
    deriv (fun s : ℝ => interiorMetric Rc Ra t s θ φ 1 1)
      r = 2 * r / (Rc ^ 2 * lapseSq Rc r ^ 2) := by
  simpa [interiorMetric, lapseSq] using (hasDerivAt_inv_lapseSq Rc r hRc h).deriv

/-- The `θθ` component differentiates to `2r`. -/
lemma deriv_metric_thth (Rc Ra t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorMetric Rc Ra t s θ φ 2 2) r = 2 * r := by
  have hfun : (fun s : ℝ => interiorMetric Rc Ra t s θ φ 2 2) = fun s => s ^ 2 := by
    funext s
    simp [interiorMetric]
  rw [hfun]
  simp

/-- The `φφ` component differentiates to `2r sin²θ`. -/
lemma deriv_metric_phph (Rc Ra t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorMetric Rc Ra t s θ φ 3 3) r = 2 * r * Real.sin θ ^ 2 := by
  have hfun : (fun s : ℝ => interiorMetric Rc Ra t s θ φ 3 3)
      = fun s => s ^ 2 * Real.sin θ ^ 2 := by
    funext s
    simp [interiorMetric]
  rw [hfun]
  simp

/-- The `φφ` component differentiates to `2r² sinθ cosθ` in `θ`. -/
lemma deriv_metric_phph_th (Rc Ra t r θ φ : ℝ) :
    deriv (fun s : ℝ => interiorMetric Rc Ra t r s φ 3 3) θ
      = 2 * r ^ 2 * Real.sin θ * Real.cos θ := by
  have hfun : (fun s : ℝ => interiorMetric Rc Ra t r s φ 3 3)
      = fun s => r ^ 2 * Real.sin s ^ 2 := by
    funext s
    simp [interiorMetric]
  rw [hfun]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-! ### B.3. Christoffel symbols

The metric depends on the coordinates only through `r` and `θ`, so the
derivative of a component in a coordinate direction is that in `r`, that in
`θ`, or zero. -/

/-- The derivative of a metric component in the direction of the coordinate
numbered `n`, at the point `(t, r, θ, φ)`. -/
def metricDeriv (Rc Ra t r θ φ : ℝ) (n i j : Fin 4) : ℝ :=
  if n = 1 then deriv (fun s : ℝ => interiorMetric Rc Ra t s θ φ i j) r
  else if n = 2 then deriv (fun s : ℝ => interiorMetric Rc Ra t r s φ i j) θ
  else 0

/-- The Christoffel symbol `Γⁱⱼₖ` of the interior metric at a point, built from
the inverse metric and the coordinate derivatives of the metric. -/
def christoffel (Rc Ra t r θ φ : ℝ) (i j k : Fin 4) : ℝ :=
  1 / 2 * ∑ m : Fin 4, interiorMetricInv Rc Ra t r θ φ i m *
    (metricDeriv Rc Ra t r θ φ j m k + metricDeriv Rc Ra t r θ φ k m j -
      metricDeriv Rc Ra t r θ φ m j k)

/-- `Γᵗₜᵣ = A'/A`, with `A` the lapse coefficient. -/
lemma christoffel_t_tr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    christoffel Rc Ra t r θ φ 0 0 1
      = r / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r) * lapseCoeff Rc Ra r) := by
  simp only [christoffel, Fin.sum_univ_four]
  simp only [metricDeriv]
  simp [interiorMetric, interiorMetricInv]
  rw [deriv_sq_lapseCoeff Rc Ra r hRc h]
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  field_simp [hA, hs0]
  ring

/-- `Γʳₜₜ = a A A'`, with `a = 1 - r²/Rc²` and `A` the lapse coefficient. -/
lemma christoffel_r_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    christoffel Rc Ra t r θ φ 1 0 0
      = lapseSq Rc r * lapseCoeff Rc Ra r *
          (r / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r))) := by
  simp only [christoffel, Fin.sum_univ_four]
  simp only [metricDeriv]
  simp [interiorMetric, interiorMetricInv]
  rw [deriv_sq_lapseCoeff Rc Ra r hRc h]
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  field_simp [hs0]
  simp only [lapseSq]
  field_simp
  ring

/-- `Γʳᵣᵣ = r/(Rc² a)`, with `a = 1 - r²/Rc²`. -/
lemma christoffel_r_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    christoffel Rc Ra t r θ φ 1 1 1 = r / (Rc ^ 2 * lapseSq Rc r) := by
  have hne : lapseSq Rc r ≠ 0 := ne_of_gt h
  simp only [christoffel, Fin.sum_univ_four, metricDeriv]
  rw [deriv_metric_rr Rc Ra t r θ φ hRc hne]
  simp [interiorMetric, interiorMetricInv, lapseSq]
  field_simp [hRc, hne]

/-- `Γʳθθ = -r a`. -/
lemma christoffel_r_thth (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 2 2 = -r * lapseSq Rc r := by
  simp [christoffel, metricDeriv, interiorMetric, interiorMetricInv, lapseSq]
  ring

/-- `Γθᵣθ = 1/r`. -/
lemma christoffel_th_rth (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    christoffel Rc Ra t r θ φ 2 1 2 = 1 / r := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]
  field_simp

/-- `Γʳφφ = -r a sin²θ`. -/
lemma christoffel_r_phph (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 3 3 = -r * lapseSq Rc r * Real.sin θ ^ 2 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv,
    lapseSq]
  ring

/-- `Γθφφ = -sinθ cosθ`. -/
lemma christoffel_th_phph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    christoffel Rc Ra t r θ φ 2 3 3 = -Real.sin θ * Real.cos θ := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]
  field_simp [hr]

/-- `Γφᵣφ = 1/r`. -/
lemma christoffel_ph_rph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    christoffel Rc Ra t r θ φ 3 1 3 = 1 / r := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]
  field_simp [hr, hsin]

/-- `Γφθφ = cot θ`. -/
lemma christoffel_ph_thph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    christoffel Rc Ra t r θ φ 3 2 3 = Real.cos θ / Real.sin θ := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]
  field_simp [hr, hsin]

/-- The `r`-derivative of `Γʳθθ`, which the angular Ricci components need. -/
lemma deriv_christoffel_r_thth (Rc Ra t r θ φ : ℝ) :
    deriv (fun s : ℝ => christoffel Rc Ra t s θ φ 1 2 2) r
      = -(1 - 3 * r ^ 2 / Rc ^ 2) := by
  have h : (fun s : ℝ => christoffel Rc Ra t s θ φ 1 2 2)
      = fun s => -s * lapseSq Rc s := by
    funext s
    rw [christoffel_r_thth Rc Ra t s θ φ]
  rw [h]
  have hd : HasDerivAt (fun s : ℝ => -s * lapseSq Rc s)
      (-(lapseSq Rc r) + r * (2 * r / Rc ^ 2)) r := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) r := (hasDerivAt_id r).neg
    have h2 := h1.mul (hasDerivAt_lapseSq Rc r)
    convert h2 using 1
    ring
  rw [hd.deriv]
  simp [lapseSq]
  ring

/-- The `r`-derivative of `Γθᵣθ`, off the centre. -/
lemma deriv_christoffel_th_rth (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    deriv (fun s : ℝ => christoffel Rc Ra t s θ φ 2 1 2) r = -(r ^ 2)⁻¹ := by
  have he : (fun s : ℝ => christoffel Rc Ra t s θ φ 2 1 2) =ᶠ[nhds r] fun s => s⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    rw [christoffel_th_rth Rc Ra t s θ φ hs]
    simp [one_div]
  rw [he.deriv_eq]
  exact (hasDerivAt_inv hr).deriv

/-- The `θ`-derivative of `Γθφφ`, which the angular Ricci components need. -/
lemma deriv_christoffel_th_phph_th (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    deriv (fun s : ℝ => christoffel Rc Ra t r s φ 2 3 3) θ
      = Real.sin θ ^ 2 - Real.cos θ ^ 2 := by
  have h : (fun s : ℝ => christoffel Rc Ra t r s φ 2 3 3)
      = fun s => -(Real.sin s * Real.cos s) := by
    funext s
    rw [christoffel_th_phph Rc Ra t r s φ hr]
    ring
  rw [h]
  have hd : HasDerivAt (fun s : ℝ => -(Real.sin s * Real.cos s))
      (Real.sin θ ^ 2 - Real.cos θ ^ 2) θ := by
    have h1 := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have h2 := h1.neg
    convert h2 using 1
    ring
  exact hd.deriv

/-- The derivative of the cotangent, written as `cos θ / sin θ`. -/
lemma deriv_cos_div_sin (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => Real.cos s / Real.sin s) θ = -((Real.sin θ) ^ 2)⁻¹ := by
  have hd := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin
  have hd' : deriv (fun s : ℝ => Real.cos s / Real.sin s) θ
      = (-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2 :=
    hd.deriv
  rw [hd']
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The `θ`-derivative of `Γφθφ = cot θ`, off the axis. -/
lemma deriv_christoffel_ph_thph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => christoffel Rc Ra t r s φ 3 2 3) θ
      = -((Real.sin θ) ^ 2)⁻¹ := by
  have hopen : IsOpen {y : ℝ | Real.sin y ≠ 0} :=
    isOpen_ne.preimage Real.continuous_sin
  have he : (fun s : ℝ => christoffel Rc Ra t r s φ 3 2 3)
      =ᶠ[nhds θ] fun s => Real.cos s / Real.sin s := by
    filter_upwards [hopen.mem_nhds hsin] with s hs
    rw [christoffel_ph_thph Rc Ra t r s φ hr hs]
  rw [he.deriv_eq]
  exact deriv_cos_div_sin θ hsin

/-- The metric is symmetric, which is what makes the lower indices of the
Christoffel symbols interchangeable. -/
lemma interiorMetric_symm (Rc Ra t r θ φ : ℝ) (i j : Fin 4) :
    interiorMetric Rc Ra t r θ φ i j = interiorMetric Rc Ra t r θ φ j i := by
  fin_cases i <;> fin_cases j <;> simp [interiorMetric]

/-- The derivative of a metric component may be taken in either order of its
two indices. -/
lemma metricDeriv_symm (Rc Ra t r θ φ : ℝ) (n i j : Fin 4) :
    metricDeriv Rc Ra t r θ φ n i j = metricDeriv Rc Ra t r θ φ n j i := by
  have hr : (fun s : ℝ => interiorMetric Rc Ra t s θ φ i j)
      = fun s => interiorMetric Rc Ra t s θ φ j i := by
    funext s
    exact interiorMetric_symm Rc Ra t s θ φ i j
  have hth : (fun s : ℝ => interiorMetric Rc Ra t r s φ i j)
      = fun s => interiorMetric Rc Ra t r s φ j i := by
    funext s
    exact interiorMetric_symm Rc Ra t r s φ i j
  simp only [metricDeriv]
  split_ifs <;> simp only [hr, hth]

/-- The two lower indices of a Christoffel symbol may be exchanged, since the
metric is symmetric. -/
lemma christoffel_symm (Rc Ra t r θ φ : ℝ) (i j k : Fin 4) :
    christoffel Rc Ra t r θ φ i j k = christoffel Rc Ra t r θ φ i k j := by
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [metricDeriv_symm Rc Ra t r θ φ m k j]
  ring

/-- `Γθθᵣ = 1/r`, the mirror image of `Γθᵣθ`. -/
lemma christoffel_th_thr (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) :
    christoffel Rc Ra t r θ φ 2 2 1 = 1 / r := by
  rw [christoffel_symm Rc Ra t r θ φ 2 2 1]
  exact christoffel_th_rth Rc Ra t r θ φ hr

/-- `Γφφᵣ = 1/r`, the mirror image of `Γφᵣφ`. -/
lemma christoffel_ph_phr (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    christoffel Rc Ra t r θ φ 3 3 1 = 1 / r := by
  rw [christoffel_symm Rc Ra t r θ φ 3 3 1]
  exact christoffel_ph_rph Rc Ra t r θ φ hr hsin

/-- `Γφφθ = cot θ`, the mirror image of `Γφθφ`. -/
lemma christoffel_ph_phth (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    christoffel Rc Ra t r θ φ 3 3 2 = Real.cos θ / Real.sin θ := by
  rw [christoffel_symm Rc Ra t r θ φ 3 3 2]
  exact christoffel_ph_thph Rc Ra t r θ φ hr hsin

/-- The symbol with indices `2 2 3` vanishes: of the two angular symbols with
two `θ`s and one `φ` only `Γφθφ` is a cotangent. -/
lemma christoffel_th_thph (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 2 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 0 0` vanishes. -/
lemma christoffel_t_tt (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 0 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 2 0` vanishes. -/
lemma christoffel_t_tht (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 2 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 2 1` vanishes. -/
lemma christoffel_r_thr (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 2 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 2 2` vanishes. -/
lemma christoffel_t_thth (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 2 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 2 2` vanishes. -/
lemma christoffel_th_thth (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 2 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 2 2` vanishes. -/
lemma christoffel_ph_thth (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 2 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 0 2` vanishes. -/
lemma christoffel_0_02 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 0 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 0 3` vanishes. -/
lemma christoffel_0_03 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 0 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 1 0` vanishes. -/
lemma christoffel_1_10 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 1 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 1 2` vanishes. -/
lemma christoffel_1_12 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 1 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 1 3` vanishes. -/
lemma christoffel_1_13 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 1 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 2 0` vanishes. -/
lemma christoffel_2_20 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 2 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 3 0` vanishes. -/
lemma christoffel_3_30 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 3 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 2 1` vanishes. -/
lemma christoffel_0_21 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 2 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 2 3` vanishes. -/
lemma christoffel_0_23 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 2 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 2 0` vanishes. -/
lemma christoffel_1_20 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 2 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 2 3` vanishes. -/
lemma christoffel_1_23 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 2 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 2 0` vanishes. -/
lemma christoffel_3_20 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 2 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 2 1` vanishes. -/
lemma christoffel_3_21 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 2 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 3 3` vanishes. -/
lemma christoffel_ph_phph (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 3 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-! ### B.4. The Ricci tensor

With the connection in hand the Ricci tensor is the usual contraction, built
from the coordinate derivatives of the Christoffel symbols. -/

/-- The derivative of a Christoffel symbol in the direction of the coordinate
numbered `n`, at the point `(t, r, θ, φ)`. -/
def christoffelDeriv (Rc Ra t r θ φ : ℝ) (n i j k : Fin 4) : ℝ :=
  if n = 1 then deriv (fun s : ℝ => christoffel Rc Ra t s θ φ i j k) r
  else if n = 2 then deriv (fun s : ℝ => christoffel Rc Ra t r s φ i j k) θ
  else 0

/-- The Ricci tensor of the interior metric,
`R_{jk} = ∂_m Γ^m_{jk} - ∂_k Γ^m_{jm} + Γ^m_{mn} Γ^n_{jk} - Γ^n_{jm} Γ^m_{kn}`. -/
def ricci (Rc Ra t r θ φ : ℝ) (j k : Fin 4) : ℝ :=
  Finset.univ.sum (fun m : Fin 4 => christoffelDeriv Rc Ra t r θ φ m m j k)
    - Finset.univ.sum (fun m : Fin 4 => christoffelDeriv Rc Ra t r θ φ k m j m)
    + Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
        christoffel Rc Ra t r θ φ m m n * christoffel Rc Ra t r θ φ n j k))
    - Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
        christoffel Rc Ra t r θ φ n j m * christoffel Rc Ra t r θ φ m k n))








/-- The symbol with indices `2 0 0` vanishes. -/
lemma christoffel_2_00 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 0 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 0 0` vanishes. -/
lemma christoffel_3_00 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 0 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 0 1` vanishes. -/
lemma christoffel_1_01 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 0 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 0 2` vanishes. -/
lemma christoffel_1_02 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 0 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 0 3` vanishes. -/
lemma christoffel_1_03 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 0 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 0 1` vanishes. -/
lemma christoffel_2_01 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 0 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 0 2` vanishes. -/
lemma christoffel_2_02 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 0 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 0 3` vanishes. -/
lemma christoffel_2_03 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 0 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 0 1` vanishes. -/
lemma christoffel_3_01 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 0 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 0 2` vanishes. -/
lemma christoffel_3_02 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 0 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 0 3` vanishes. -/
lemma christoffel_3_03 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 0 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-! ### B.5. The angular component of the Ricci tensor

The four sums of the Ricci contraction at `(θ, θ)`, one lemma each, and then
their combination. -/

/-- The first sum at `(θ, θ)`: only the `r`-derivative of `Γʳθθ` survives. -/
lemma ricci_thth_sum1 (Rc Ra t r θ φ : ℝ) :
    Finset.univ.sum (fun m : Fin 4 => christoffelDeriv Rc Ra t r θ φ m m 2 2)
      = -(1 - 3 * r ^ 2 / Rc ^ 2) := by
  simp [Fin.sum_univ_four, christoffelDeriv, christoffel_t_thth, christoffel_th_thth,
    christoffel_ph_thth, deriv_christoffel_r_thth]

/-- The second sum at `(θ, θ)`: only the `θ`-derivative of `Γφθφ` survives. -/
lemma ricci_thth_sum2 (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    Finset.univ.sum (fun m : Fin 4 => christoffelDeriv Rc Ra t r θ φ 2 m 2 m)
      = -((Real.sin θ) ^ 2)⁻¹ := by
  simp [Fin.sum_univ_four, christoffelDeriv, christoffel_t_tht, christoffel_r_thr,
    christoffel_th_thth, deriv_christoffel_ph_thph, hr, hsin]

/-- The third sum at `(θ, θ)`: the trace of the connection against `Γⁿθθ`. -/
lemma ricci_thth_sum3 (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
        christoffel Rc Ra t r θ φ m m n * christoffel Rc Ra t r θ φ n 2 2))
      = -(r * lapseSq Rc r) *
          (r / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r) * lapseCoeff Rc Ra r))
        - r ^ 2 / Rc ^ 2 - 2 * lapseSq Rc r := by
  have hne : lapseSq Rc r ≠ 0 := ne_of_gt h
  simp [Fin.sum_univ_four, christoffel_t_tr, christoffel_r_rr, christoffel_th_thr,
    christoffel_ph_phr, christoffel_r_thth, christoffel_t_tt, christoffel_t_tht,
    christoffel_r_thr, christoffel_t_thth, christoffel_th_thth, christoffel_ph_thth,
    christoffel_th_thph, christoffel_0_02, christoffel_0_03, christoffel_1_10,
    christoffel_1_12, christoffel_1_13, christoffel_2_20, christoffel_3_30,
    christoffel_0_21, christoffel_0_23, christoffel_1_20, christoffel_1_23,
    christoffel_3_20, christoffel_3_21, hRc, hr, h, hA, hsin]
  field_simp
  ring

/-- The fourth sum at `(θ, θ)`. -/
lemma ricci_thth_sum4 (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hsin : Real.sin θ ≠ 0) :
    Finset.univ.sum (fun m : Fin 4 => Finset.univ.sum (fun n : Fin 4 =>
        christoffel Rc Ra t r θ φ n 2 m * christoffel Rc Ra t r θ φ m 2 n))
      = -2 * lapseSq Rc r + (Real.cos θ / Real.sin θ) ^ 2 := by
  have hne : lapseSq Rc r ≠ 0 := ne_of_gt h
  simp [Fin.sum_univ_four, christoffel_th_rth, christoffel_ph_thph, christoffel_r_thth,
    christoffel_th_thr, christoffel_t_tt, christoffel_t_tht, christoffel_r_thr,
    christoffel_t_thth, christoffel_th_thth, christoffel_ph_thth, christoffel_th_thph,
    christoffel_0_02, christoffel_0_03, christoffel_1_10, christoffel_1_12,
    christoffel_1_13, christoffel_2_20, christoffel_3_30, christoffel_0_21,
    christoffel_0_23, christoffel_1_20, christoffel_1_23, christoffel_3_20,
    christoffel_3_21, hr, h, hsin]
  field_simp
  ring

/-- `R_{θθ}`, the angular component of the Ricci tensor of the interior. -/
lemma ricci_thth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 2 2
      = 2 * r ^ 2 / Rc ^ 2 - r * lapseSq Rc r *
          (r / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r) * lapseCoeff Rc Ra r)) := by
  have htrig : (Real.cos θ / Real.sin θ) ^ 2 = ((Real.sin θ) ^ 2)⁻¹ - 1 := by
    have h1 : ((Real.sin θ) ^ 2)⁻¹ - (Real.cos θ / Real.sin θ) ^ 2 = 1 := by
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq θ]
    linarith
  simp only [ricci]
  rw [ricci_thth_sum1, ricci_thth_sum2 Rc Ra t r θ φ hr hsin,
    ricci_thth_sum3 Rc Ra t r θ φ hRc hr h hA hsin,
    ricci_thth_sum4 Rc Ra t r θ φ hr h hsin]
  rw [htrig]
  ring

/-! ### B.6. The time-time component of the Ricci tensor

`Γʳₜₜ` is `r √a A/(2Rc²)`, whose derivative is one of the four sums; the rest
of the contraction is the same connection trace as before. -/

/-- `Γʳₜₜ` in the form `r √a A/(2Rc²)`, which is what differentiates cleanly. -/
lemma christoffel_r_tt' (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    christoffel Rc Ra t r θ φ 1 0 0
      = r * Real.sqrt (lapseSq Rc r) * lapseCoeff Rc Ra r / (2 * Rc ^ 2) := by
  rw [christoffel_r_tt Rc Ra t r θ φ hRc h]
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have hs : Real.sqrt (lapseSq Rc r) ^ 2 = lapseSq Rc r := Real.sq_sqrt (le_of_lt h)
  field_simp
  ring_nf
  rw [hs]
  ring

/-- The `r`-derivative of `Γʳₜₜ`, in the differentiated form. -/
lemma deriv_christoffel_r_tt' (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    deriv (fun s : ℝ =>
        s * Real.sqrt (lapseSq Rc s) * lapseCoeff Rc Ra s / (2 * Rc ^ 2)) r
      = (Real.sqrt (lapseSq Rc r) * lapseCoeff Rc Ra r
          - r ^ 2 * lapseCoeff Rc Ra r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r))
          + r ^ 2 / (2 * Rc ^ 2)) / (2 * Rc ^ 2) := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have h1 := (hasDerivAt_id r).mul (hasDerivAt_sqrt_lapseSq Rc r hRc h)
  have h2 := h1.mul (hasDerivAt_lapseCoeff Rc Ra r hRc h)
  have h3 : HasDerivAt
      (fun s : ℝ => s * Real.sqrt (lapseSq Rc s) * lapseCoeff Rc Ra s / (2 * Rc ^ 2))
      (((1 * Real.sqrt (lapseSq Rc r) + r * (-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r))))
          * lapseCoeff Rc Ra r
        + r * Real.sqrt (lapseSq Rc r) *
            (0 - 1 / 2 * (-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r)))))
        / (2 * Rc ^ 2)) r := by
    simpa using h2.div_const (2 * Rc ^ 2)
  rw [h3.deriv]
  field_simp
  ring

/-- The `r`-derivative of `Γʳₜₜ`, which the time-time Ricci component needs. -/
lemma deriv_christoffel_r_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < lapseSq Rc r) :
    deriv (fun s : ℝ => christoffel Rc Ra t s θ φ 1 0 0) r
      = (Real.sqrt (lapseSq Rc r) * lapseCoeff Rc Ra r
          - r ^ 2 * lapseCoeff Rc Ra r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r))
          + r ^ 2 / (2 * Rc ^ 2)) / (2 * Rc ^ 2) := by
  have hcont : Continuous (fun s : ℝ => lapseSq Rc s) := by
    unfold lapseSq
    fun_prop
  have hopen : IsOpen {s : ℝ | 0 < lapseSq Rc s} := isOpen_lt continuous_const hcont
  have hfun : (fun s : ℝ => christoffel Rc Ra t s θ φ 1 0 0)
      =ᶠ[nhds r]
        fun s => s * Real.sqrt (lapseSq Rc s) * lapseCoeff Rc Ra s / (2 * Rc ^ 2) := by
    filter_upwards [hopen.mem_nhds h] with s hs
    exact christoffel_r_tt' Rc Ra t s θ φ hRc hs
  rw [hfun.deriv_eq]
  exact deriv_christoffel_r_tt' Rc Ra r hRc h

/-! ### B.7. `R_tt`

The first sum carries the derivative of `Γʳₜₜ`, the third the connection trace
against `Γʳₜₜ`, and the fourth two copies of `A'/A` against `Γʳₜₜ`. -/

/-- `R_tt = 3 √a A/(2Rc²)`, the time-time component of the Ricci tensor. -/
lemma ricci_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 0 0
      = 3 * Real.sqrt (lapseSq Rc r) * lapseCoeff Rc Ra r / (2 * Rc ^ 2) := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have hne : lapseSq Rc r ≠ 0 := ne_of_gt h
  have hs : Real.sqrt (lapseSq Rc r) ^ 2 = lapseSq Rc r := Real.sq_sqrt (le_of_lt h)
  simp [ricci, Fin.sum_univ_four, christoffelDeriv, christoffel_t_tr, christoffel_r_tt',
    christoffel_r_rr, christoffel_th_thr, christoffel_ph_phr, christoffel_t_tt,
    christoffel_t_tht, christoffel_r_thr, christoffel_t_thth, christoffel_th_thth,
    christoffel_ph_thth, christoffel_th_thph, christoffel_2_00, christoffel_3_00,
    christoffel_1_01, christoffel_1_02, christoffel_1_03, christoffel_2_01,
    christoffel_2_02, christoffel_2_03, christoffel_3_01, christoffel_3_02,
    christoffel_3_03, christoffel_0_02, christoffel_0_03,
    deriv_christoffel_r_tt, deriv_christoffel_r_tt', hRc, hr, h, hA, hsin]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- The symbol with indices `0 1 1` vanishes. -/
lemma christoffel_0_11 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 1 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 1 1` vanishes. -/
lemma christoffel_2_11 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 1 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 1 1` vanishes. -/
lemma christoffel_3_11 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 1 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 1 0` vanishes. -/
lemma christoffel_2_10 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 1 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 1 2` vanishes. -/
lemma christoffel_0_12 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 1 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 1 0` vanishes. -/
lemma christoffel_3_10 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 1 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 1 3` vanishes. -/
lemma christoffel_0_13 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 1 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `3 1 2` vanishes. -/
lemma christoffel_3_12 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 3 1 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 1 3` vanishes. -/
lemma christoffel_2_13 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 1 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-! ### B.8. The radial component of the Ricci tensor

`R_rr` consumes four radial derivatives and the squares of two symbols. The
pieces are named rather than expanded: `A'` and `A''` become their own
definitions, so that the squares `(A'/A)²` that appear in two of the sums
cancel before anything is put over a common denominator, and the radical is
never squared.

### B.8.1. The first two derivatives of the lapse coefficient -/

/-- `A'`, the derivative of the lapse coefficient in `r`. -/
def lapseCoeffPrime (Rc r : ℝ) : ℝ := r / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r))

/-- `A''`, the second derivative of the lapse coefficient in `r`. -/
def lapseCoeffSecond (Rc r : ℝ) : ℝ :=
  (1 / (2 * Rc ^ 2)) * (1 / Real.sqrt (lapseSq Rc r)
    + r ^ 2 / (Rc ^ 2 * lapseSq Rc r * Real.sqrt (lapseSq Rc r)))

/-- The lapse coefficient differentiates to `A'`. -/
lemma hasDerivAt_lapseCoeff' (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    HasDerivAt (lapseCoeff Rc Ra) (lapseCoeffPrime Rc r) r := by
  have hd := hasDerivAt_lapseCoeff Rc Ra r hRc h
  convert hd using 1
  simp [lapseCoeffPrime]
  ring

/-- `A'` differentiates to `A''`. -/
lemma hasDerivAt_lapseCoeffPrime (Rc r : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    HasDerivAt (lapseCoeffPrime Rc) (lapseCoeffSecond Rc r) r := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have h_a : HasDerivAt (fun s : ℝ => 2 * Rc ^ 2 * Real.sqrt (lapseSq Rc s))
      (2 * Rc ^ 2 * (-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r)))) r :=
    (hasDerivAt_sqrt_lapseSq Rc r hRc h).const_mul (2 * Rc ^ 2)
  have hg0 : 2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hRc)) hs0
  have hq := (hasDerivAt_id r).div h_a hg0
  convert hq using 1
  · funext s
    simp [lapseCoeffPrime]
  · simp only [lapseCoeffSecond]
    field_simp
    simp only [id_eq]
    rw [Real.sq_sqrt (le_of_lt h)]
    ring

/-- The combination of `A''` and `A'` that `R_rr` produces is a single term. -/
lemma lapseCoeffSecond_sub (Rc r : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r) :
    lapseCoeffSecond Rc r - r * lapseCoeffPrime Rc r / (Rc ^ 2 * lapseSq Rc r)
      = 1 / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r)) := by
  simp only [lapseCoeffSecond, lapseCoeffPrime]
  field_simp
  ring

/-! ### B.8.2. `A'/A` and its derivative

`Γᵗₜᵣ` is exactly `A'/A`, so its two radial versions and its derivative are
statements about the lapse coefficient alone. -/

/-- `Γᵗₜᵣ = A'/A` in terms of `A'`. -/
lemma christoffel_t_tr' (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    christoffel Rc Ra t r θ φ 0 0 1 = lapseCoeffPrime Rc r / lapseCoeff Rc Ra r := by
  rw [christoffel_t_tr Rc Ra t r θ φ hRc h hA]
  simp only [lapseCoeffPrime]
  field_simp

/-- `Γᵗᵣₜ = A'/A`, the mirror image. -/
lemma christoffel_t_rt' (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (h : 0 < lapseSq Rc r)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    christoffel Rc Ra t r θ φ 0 1 0 = lapseCoeffPrime Rc r / lapseCoeff Rc Ra r := by
  rw [christoffel_symm Rc Ra t r θ φ 0 1 0]
  exact christoffel_t_tr' Rc Ra t r θ φ hRc h hA

/-- The radial derivative of `Γᵗᵣₜ`, which is `(A'/A)' = A''/A - (A'/A)²`. -/
lemma deriv_christoffel_t_rt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) :
    deriv (fun s : ℝ => christoffel Rc Ra t s θ φ 0 1 0) r
      = lapseCoeffSecond Rc r / lapseCoeff Rc Ra r
        - (lapseCoeffPrime Rc r / lapseCoeff Rc Ra r) ^ 2 := by
  have hcont : Continuous (fun s : ℝ => lapseSq Rc s) := by
    unfold lapseSq
    fun_prop
  have hopen : IsOpen {s : ℝ | 0 < lapseSq Rc s} := isOpen_lt continuous_const hcont
  have hcontA : Continuous (fun s : ℝ => lapseCoeff Rc Ra s) := by
    unfold lapseCoeff
    fun_prop
  have hopenA : IsOpen {s : ℝ | lapseCoeff Rc Ra s ≠ 0} := isOpen_ne.preimage hcontA
  have hfun : (fun s : ℝ => christoffel Rc Ra t s θ φ 0 1 0) =ᶠ[nhds r]
      fun s => lapseCoeffPrime Rc s / lapseCoeff Rc Ra s := by
    filter_upwards [hopen.mem_nhds h, hopenA.mem_nhds hA] with s hs hsA
    exact christoffel_t_rt' Rc Ra t s θ φ hRc hs hsA
  rw [hfun.deriv_eq]
  have hd := (hasDerivAt_lapseCoeffPrime Rc r hRc h).div
    (hasDerivAt_lapseCoeff' Rc Ra r hRc h) hA
  have hd' : deriv (fun s : ℝ => lapseCoeffPrime Rc s / lapseCoeff Rc Ra s) r
      = (lapseCoeffSecond Rc r * lapseCoeff Rc Ra r
          - lapseCoeffPrime Rc r * lapseCoeffPrime Rc r) / lapseCoeff Rc Ra r ^ 2 :=
    hd.deriv
  rw [hd']
  field_simp

/-! ### B.8.3. The other three radial derivatives -/

/-- The radial derivative of `Γʳᵣᵣ`. -/
lemma deriv_christoffel_r_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < lapseSq Rc r) :
    deriv (fun s : ℝ => christoffel Rc Ra t s θ φ 1 1 1) r
      = (1 + r ^ 2 / Rc ^ 2) / (Rc ^ 2 * lapseSq Rc r ^ 2) := by
  have hne : lapseSq Rc r ≠ 0 := ne_of_gt h
  have hcont : Continuous (fun s : ℝ => lapseSq Rc s) := by
    unfold lapseSq
    fun_prop
  have hopen : IsOpen {s : ℝ | 0 < lapseSq Rc s} := isOpen_lt continuous_const hcont
  have hfun : (fun s : ℝ => christoffel Rc Ra t s θ φ 1 1 1) =ᶠ[nhds r]
      fun s => s / (Rc ^ 2 * lapseSq Rc s) := by
    filter_upwards [hopen.mem_nhds h] with s hs
    rw [christoffel_r_rr Rc Ra t s θ φ hRc hs]
  rw [hfun.deriv_eq]
  have hg : HasDerivAt (fun s : ℝ => Rc ^ 2 * lapseSq Rc s) (Rc ^ 2 * (-2 * r / Rc ^ 2)) r :=
    (hasDerivAt_lapseSq Rc r).const_mul (Rc ^ 2)
  have hg0 : Rc ^ 2 * lapseSq Rc r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hRc) hne
  have hq := (hasDerivAt_id r).div hg hg0
  have hq' : deriv (fun s : ℝ => s / (Rc ^ 2 * lapseSq Rc s)) r
      = (1 * (Rc ^ 2 * lapseSq Rc r) - r * (Rc ^ 2 * (-2 * r / Rc ^ 2)))
        / (Rc ^ 2 * lapseSq Rc r) ^ 2 := hq.deriv
  rw [hq']
  simp only [lapseSq]
  field_simp
  ring

/-- The radial derivative of `Γφᵣφ`, off the centre. -/
lemma deriv_christoffel_ph_rph (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => christoffel Rc Ra t s θ φ 3 1 3) r = -(r ^ 2)⁻¹ := by
  have he : (fun s : ℝ => christoffel Rc Ra t s θ φ 3 1 3) =ᶠ[nhds r] fun s => s⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    rw [christoffel_ph_rph Rc Ra t s θ φ hs hsin]
    simp [one_div]
  rw [he.deriv_eq]
  exact (hasDerivAt_inv hr).deriv

/-! ### B.8.4. `R_rr` -/

/-- `R_rr = 2/(Rc² a) - 1/(2Rc² A √a)`, the radial component of the Ricci
tensor; this is `(4A - √a)/(2Rc² a A)` and equals `4π(ρ - p)/a`. -/
lemma ricci_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 1 1
      = 2 / (Rc ^ 2 * lapseSq Rc r)
        - 1 / (2 * Rc ^ 2 * lapseCoeff Rc Ra r * Real.sqrt (lapseSq Rc r)) := by
  have hsub := lapseCoeffSecond_sub Rc r hRc h
  have hA'' : lapseCoeffSecond Rc r
      = r * lapseCoeffPrime Rc r / (Rc ^ 2 * lapseSq Rc r)
        + 1 / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r)) := by
    linarith
  simp [ricci, Fin.sum_univ_four, christoffelDeriv, christoffel_t_tr',
    christoffel_t_rt', christoffel_r_rr, christoffel_th_rth, christoffel_ph_rph,
    christoffel_th_thr, christoffel_ph_phr, christoffel_t_tt, christoffel_t_tht,
    christoffel_r_thr, christoffel_t_thth, christoffel_th_thth, christoffel_ph_thth,
    christoffel_th_thph, christoffel_0_11, christoffel_2_11, christoffel_3_11,
    christoffel_2_10, christoffel_0_12, christoffel_3_10, christoffel_0_13,
    christoffel_3_12, christoffel_2_13, christoffel_1_10, christoffel_1_12,
    christoffel_1_13, christoffel_2_00, christoffel_3_00, christoffel_0_02,
    christoffel_0_03, christoffel_2_20, christoffel_3_30, christoffel_0_21,
    christoffel_0_23, christoffel_1_20, christoffel_1_23, christoffel_3_20,
    christoffel_3_21, deriv_christoffel_t_rt, deriv_christoffel_r_rr,
    deriv_christoffel_th_rth, deriv_christoffel_ph_rph, hRc, hr, h, hA, hsin]
  rw [hA'']
  field_simp
  ring

/-- The symbol with indices `0 3 3` vanishes. -/
lemma christoffel_0_33 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 3 3 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 3 0` vanishes. -/
lemma christoffel_0_30 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 3 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 3 1` vanishes. -/
lemma christoffel_0_31 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 3 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `0 3 2` vanishes. -/
lemma christoffel_0_32 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 0 3 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 3 0` vanishes. -/
lemma christoffel_1_30 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 3 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 3 1` vanishes. -/
lemma christoffel_1_31 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 3 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `1 3 2` vanishes. -/
lemma christoffel_1_32 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 1 3 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 3 0` vanishes. -/
lemma christoffel_2_30 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 3 0 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 3 1` vanishes. -/
lemma christoffel_2_31 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 3 1 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-- The symbol with indices `2 3 2` vanishes. -/
lemma christoffel_2_32 (Rc Ra t r θ φ : ℝ) :
    christoffel Rc Ra t r θ φ 2 3 2 = 0 := by
  simp [christoffel, metricDeriv, Fin.sum_univ_four, interiorMetric, interiorMetricInv]

/-! ### B.9. The other angular component of the Ricci tensor

The `φφ` sums repeat the angular ones with an extra `sin²θ` on the `φφ`
components, and the sphere's symmetry says the result is `sin²θ R_θθ`. Both
`θ`-derivatives involved are already in hand. -/

/-- The derivative of `r a`, in the shape the angular sums produce. -/
lemma deriv_mul_lapseSq (Rc r : ℝ) :
    deriv (fun s : ℝ => s * lapseSq Rc s) r = 1 - 3 * r ^ 2 / Rc ^ 2 := by
  have hp : HasDerivAt (fun s : ℝ => s ^ 3 / Rc ^ 2) (3 * r ^ 2 / Rc ^ 2) r := by
    simpa using (hasDerivAt_pow 3 r).div_const (Rc ^ 2)
  have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) r := hasDerivAt_id r
  have h := hid.sub hp
  have hd : HasDerivAt (fun s : ℝ => s - s ^ 3 / Rc ^ 2) (1 - 3 * r ^ 2 / Rc ^ 2) r := by
    convert h using 1
  have hfun : (fun s : ℝ => s * lapseSq Rc s) = fun s => s - s ^ 3 / Rc ^ 2 := by
    funext s
    simp [lapseSq]
    ring
  rw [hfun, hd.deriv]

/-- `R_φφ = sin²θ (2r²/Rc² - r a A'/A)`, which is `sin²θ R_θθ`. -/
lemma ricci_phph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 3 3
      = Real.sin θ ^ 2 * (2 * r ^ 2 / Rc ^ 2
          - r * lapseSq Rc r * (lapseCoeffPrime Rc r / lapseCoeff Rc Ra r)) := by
  simp [ricci, Fin.sum_univ_four, christoffelDeriv, christoffel_r_phph,
    christoffel_th_phph, christoffel_ph_phph, christoffel_t_tr', christoffel_r_rr,
    christoffel_th_thr, christoffel_ph_phr, christoffel_ph_phth, christoffel_t_tt,
    christoffel_t_tht, christoffel_r_thr, christoffel_t_thth, christoffel_th_thth,
    christoffel_ph_thth, christoffel_th_thph, christoffel_0_33, christoffel_0_30,
    christoffel_0_31, christoffel_0_32, christoffel_1_30, christoffel_1_31,
    christoffel_1_32, christoffel_2_30, christoffel_2_31, christoffel_2_32,
    christoffel_3_30, christoffel_0_02, christoffel_0_03, christoffel_1_10,
    christoffel_1_12, christoffel_1_13, christoffel_2_20, christoffel_2_00,
    christoffel_3_00, christoffel_1_20, christoffel_1_23, christoffel_2_10,
    christoffel_2_13, christoffel_0_21, christoffel_0_23, christoffel_3_20,
    christoffel_3_21, christoffel_0_11, christoffel_2_11, christoffel_3_11,
    deriv_mul_lapseSq, deriv_christoffel_th_phph_th, hRc, hr, h, hA, hsin]
  field_simp
  ring_nf


/-- `Γ^φ_{rφ} = 1/r` does not depend on `θ`, so its `θ`-derivative vanishes. -/
lemma deriv_christoffel_ph_rph_th (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => christoffel Rc Ra t r s φ 3 1 3) θ = 0 := by
  have hopen : IsOpen {y : ℝ | Real.sin y ≠ 0} :=
    isOpen_ne.preimage Real.continuous_sin
  have he : (fun s : ℝ => christoffel Rc Ra t r s φ 3 1 3) =ᶠ[nhds θ] fun s => 1 / r := by
    filter_upwards [hopen.mem_nhds hsin] with s hs
    rw [christoffel_ph_rph Rc Ra t r s φ hr hs]
  rw [he.deriv_eq]
  simp

/-- `Γᵗᵣₜ = A'/A` does not depend on `θ` either, so its `θ`-derivative vanishes. -/
lemma deriv_christoffel_t_rt_th (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) :
    deriv (fun s : ℝ => christoffel Rc Ra t r s φ 0 1 0) θ = 0 := by
  have he : (fun s : ℝ => christoffel Rc Ra t r s φ 0 1 0)
      =ᶠ[nhds θ] fun _ => r / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r)
          * lapseCoeff Rc Ra r) := by
    filter_upwards with s
    rw [christoffel_symm Rc Ra t r s φ 0 1 0,
      christoffel_t_tr Rc Ra t r s φ hRc h hA]
  rw [he.deriv_eq]
  simp

/-- `Γφθφ = cot θ` carries no `r`, so its `r`-derivative vanishes. -/
lemma deriv_christoffel_ph_thph_r (Rc Ra t r θ φ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => christoffel Rc Ra t s θ φ 3 2 3) r = 0 := by
  have he : (fun s : ℝ => christoffel Rc Ra t s θ φ 3 2 3)
      =ᶠ[nhds r] fun _ => Real.cos θ / Real.sin θ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    rw [christoffel_ph_thph Rc Ra t s θ φ hs hsin]
  rw [he.deriv_eq]
  simp

/-- The component `(0, 1)` of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma ricci_tr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 0 1 = 0 := by
  simp [ricci, Fin.sum_univ_four, christoffelDeriv,
    christoffel_r_tt, christoffel_t_tr', christoffel_t_rt', christoffel_r_rr,
    christoffel_r_thth, christoffel_th_rth, christoffel_th_thr, christoffel_r_phph,
    christoffel_th_phph, christoffel_ph_rph, christoffel_ph_phr, christoffel_ph_thph,
    christoffel_ph_phth, christoffel_th_thph, christoffel_ph_phph,
    christoffel_ph_thth, christoffel_t_tt,
    christoffel_t_tht, christoffel_r_thr, christoffel_t_thth, christoffel_th_thth,
    christoffel_0_02, christoffel_0_03, christoffel_1_10, christoffel_1_12, christoffel_1_13,
    christoffel_2_20, christoffel_3_30, christoffel_0_21, christoffel_0_23, christoffel_1_20,
    christoffel_1_23, christoffel_3_20, christoffel_3_21, christoffel_2_00, christoffel_3_00,
    christoffel_1_01, christoffel_1_02, christoffel_1_03, christoffel_2_01, christoffel_2_02,
    christoffel_2_03, christoffel_3_01, christoffel_3_02, christoffel_3_03, christoffel_0_11,
    christoffel_2_11, christoffel_3_11, christoffel_2_10, christoffel_0_12, christoffel_3_10,
    christoffel_0_13, christoffel_3_12, christoffel_2_13, christoffel_0_33, christoffel_0_30,
    christoffel_0_31, christoffel_0_32, christoffel_1_30, christoffel_1_31, christoffel_1_32,
    christoffel_2_30, christoffel_2_31, christoffel_2_32, deriv_sq_lapseCoeff,
    deriv_neg_sq_lapseCoeff, deriv_metric_rr, deriv_metric_thth, deriv_metric_phph,
    deriv_metric_phph_th, deriv_christoffel_r_thth, deriv_christoffel_th_rth,
    deriv_christoffel_th_phph_th, deriv_cos_div_sin, deriv_christoffel_ph_thph,
    deriv_christoffel_r_tt', deriv_christoffel_r_tt, deriv_christoffel_t_rt,
    deriv_christoffel_r_rr, deriv_christoffel_ph_rph, deriv_mul_lapseSq,
    deriv_christoffel_ph_rph_th, hRc, hr, h, hA, hsin] <;> try ring

/-- The component `(0, 2)` of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma ricci_tth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 0 2 = 0 := by
  simp [ricci, Fin.sum_univ_four, christoffelDeriv,
    christoffel_r_tt, christoffel_t_tr', christoffel_t_rt', christoffel_r_rr,
    christoffel_r_thth, christoffel_th_rth, christoffel_th_thr, christoffel_r_phph,
    christoffel_th_phph, christoffel_ph_rph, christoffel_ph_phr, christoffel_ph_thph,
    christoffel_ph_phth, christoffel_th_thph, christoffel_ph_phph,
    christoffel_ph_thth, christoffel_t_tt,
    christoffel_t_tht, christoffel_r_thr, christoffel_t_thth, christoffel_th_thth,
    christoffel_0_02, christoffel_0_03, christoffel_1_10, christoffel_1_12, christoffel_1_13,
    christoffel_2_20, christoffel_3_30, christoffel_0_21, christoffel_0_23, christoffel_1_20,
    christoffel_1_23, christoffel_3_20, christoffel_3_21, christoffel_2_00, christoffel_3_00,
    christoffel_1_01, christoffel_1_02, christoffel_1_03, christoffel_2_01, christoffel_2_02,
    christoffel_2_03, christoffel_3_01, christoffel_3_02, christoffel_3_03, christoffel_0_11,
    christoffel_2_11, christoffel_3_11, christoffel_2_10, christoffel_0_12, christoffel_3_10,
    christoffel_0_13, christoffel_3_12, christoffel_2_13, christoffel_0_33, christoffel_0_30,
    christoffel_0_31, christoffel_0_32, christoffel_1_30, christoffel_1_31, christoffel_1_32,
    christoffel_2_30, christoffel_2_31, christoffel_2_32, deriv_sq_lapseCoeff,
    deriv_neg_sq_lapseCoeff, deriv_metric_rr, deriv_metric_thth, deriv_metric_phph,
    deriv_metric_phph_th, deriv_christoffel_r_thth, deriv_christoffel_th_rth,
    deriv_christoffel_th_phph_th, deriv_cos_div_sin, deriv_christoffel_ph_thph,
    deriv_christoffel_r_tt', deriv_christoffel_r_tt, deriv_christoffel_t_rt,
    deriv_christoffel_r_rr, deriv_christoffel_ph_rph, deriv_mul_lapseSq,
    deriv_christoffel_ph_rph_th, hRc, hr, h, hA, hsin] <;> try ring

/-- The component `(0, 3)` of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma ricci_tph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 0 3 = 0 := by
  simp [ricci, Fin.sum_univ_four, christoffelDeriv,
    christoffel_r_tt, christoffel_t_tr', christoffel_t_rt', christoffel_r_rr,
    christoffel_r_thth, christoffel_th_rth, christoffel_th_thr, christoffel_r_phph,
    christoffel_th_phph, christoffel_ph_rph, christoffel_ph_phr, christoffel_ph_thph,
    christoffel_ph_phth, christoffel_th_thph, christoffel_ph_phph,
    christoffel_ph_thth, christoffel_t_tt,
    christoffel_t_tht, christoffel_r_thr, christoffel_t_thth, christoffel_th_thth,
    christoffel_0_02, christoffel_0_03, christoffel_1_10, christoffel_1_12, christoffel_1_13,
    christoffel_2_20, christoffel_3_30, christoffel_0_21, christoffel_0_23, christoffel_1_20,
    christoffel_1_23, christoffel_3_20, christoffel_3_21, christoffel_2_00, christoffel_3_00,
    christoffel_1_01, christoffel_1_02, christoffel_1_03, christoffel_2_01, christoffel_2_02,
    christoffel_2_03, christoffel_3_01, christoffel_3_02, christoffel_3_03, christoffel_0_11,
    christoffel_2_11, christoffel_3_11, christoffel_2_10, christoffel_0_12, christoffel_3_10,
    christoffel_0_13, christoffel_3_12, christoffel_2_13, christoffel_0_33, christoffel_0_30,
    christoffel_0_31, christoffel_0_32, christoffel_1_30, christoffel_1_31, christoffel_1_32,
    christoffel_2_30, christoffel_2_31, christoffel_2_32, deriv_sq_lapseCoeff,
    deriv_neg_sq_lapseCoeff, deriv_metric_rr, deriv_metric_thth, deriv_metric_phph,
    deriv_metric_phph_th, deriv_christoffel_r_thth, deriv_christoffel_th_rth,
    deriv_christoffel_th_phph_th, deriv_cos_div_sin, deriv_christoffel_ph_thph,
    deriv_christoffel_r_tt', deriv_christoffel_r_tt, deriv_christoffel_t_rt,
    deriv_christoffel_r_rr, deriv_christoffel_ph_rph, deriv_mul_lapseSq,
    deriv_christoffel_ph_rph_th, hRc, hr, h, hA, hsin] <;> try ring

/-- The component `(1, 2)` of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma ricci_rth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 1 2 = 0 := by
  simp [ricci, Fin.sum_univ_four, christoffelDeriv,
    christoffel_r_tt, christoffel_t_tr', christoffel_t_rt', christoffel_r_rr,
    christoffel_r_thth, christoffel_th_rth, christoffel_th_thr, christoffel_r_phph,
    christoffel_th_phph, christoffel_ph_rph, christoffel_ph_phr, christoffel_ph_thph,
    christoffel_ph_phth, christoffel_th_thph, christoffel_ph_phph,
    christoffel_ph_thth, christoffel_t_tt,
    christoffel_t_tht, christoffel_r_thr, christoffel_t_thth, christoffel_th_thth,
    christoffel_0_02, christoffel_0_03, christoffel_1_10, christoffel_1_12, christoffel_1_13,
    christoffel_2_20, christoffel_3_30, christoffel_0_21, christoffel_0_23, christoffel_1_20,
    christoffel_1_23, christoffel_3_20, christoffel_3_21, christoffel_2_00, christoffel_3_00,
    christoffel_1_01, christoffel_1_02, christoffel_1_03, christoffel_2_01, christoffel_2_02,
    christoffel_2_03, christoffel_3_01, christoffel_3_02, christoffel_3_03, christoffel_0_11,
    christoffel_2_11, christoffel_3_11, christoffel_2_10, christoffel_0_12, christoffel_3_10,
    christoffel_0_13, christoffel_3_12, christoffel_2_13, christoffel_0_33, christoffel_0_30,
    christoffel_0_31, christoffel_0_32, christoffel_1_30, christoffel_1_31, christoffel_1_32,
    christoffel_2_30, christoffel_2_31, christoffel_2_32, deriv_sq_lapseCoeff,
    deriv_neg_sq_lapseCoeff, deriv_metric_rr, deriv_metric_thth, deriv_metric_phph,
    deriv_metric_phph_th, deriv_christoffel_r_thth, deriv_christoffel_th_rth,
    deriv_christoffel_th_phph_th, deriv_cos_div_sin, deriv_christoffel_ph_thph,
    deriv_christoffel_r_tt', deriv_christoffel_r_tt, deriv_christoffel_t_rt,
    deriv_christoffel_r_rr, deriv_christoffel_ph_rph, deriv_mul_lapseSq,
    deriv_christoffel_ph_rph_th, hRc, hr, h, hA, hsin] <;> try ring

/-- The component `(1, 3)` of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma ricci_rph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 1 3 = 0 := by
  simp [ricci, Fin.sum_univ_four, christoffelDeriv,
    christoffel_r_tt, christoffel_t_tr', christoffel_t_rt', christoffel_r_rr,
    christoffel_r_thth, christoffel_th_rth, christoffel_th_thr, christoffel_r_phph,
    christoffel_th_phph, christoffel_ph_rph, christoffel_ph_phr, christoffel_ph_thph,
    christoffel_ph_phth, christoffel_th_thph, christoffel_ph_phph,
    christoffel_ph_thth, christoffel_t_tt,
    christoffel_t_tht, christoffel_r_thr, christoffel_t_thth, christoffel_th_thth,
    christoffel_0_02, christoffel_0_03, christoffel_1_10, christoffel_1_12, christoffel_1_13,
    christoffel_2_20, christoffel_3_30, christoffel_0_21, christoffel_0_23, christoffel_1_20,
    christoffel_1_23, christoffel_3_20, christoffel_3_21, christoffel_2_00, christoffel_3_00,
    christoffel_1_01, christoffel_1_02, christoffel_1_03, christoffel_2_01, christoffel_2_02,
    christoffel_2_03, christoffel_3_01, christoffel_3_02, christoffel_3_03, christoffel_0_11,
    christoffel_2_11, christoffel_3_11, christoffel_2_10, christoffel_0_12, christoffel_3_10,
    christoffel_0_13, christoffel_3_12, christoffel_2_13, christoffel_0_33, christoffel_0_30,
    christoffel_0_31, christoffel_0_32, christoffel_1_30, christoffel_1_31, christoffel_1_32,
    christoffel_2_30, christoffel_2_31, christoffel_2_32, deriv_sq_lapseCoeff,
    deriv_neg_sq_lapseCoeff, deriv_metric_rr, deriv_metric_thth, deriv_metric_phph,
    deriv_metric_phph_th, deriv_christoffel_r_thth, deriv_christoffel_th_rth,
    deriv_christoffel_th_phph_th, deriv_cos_div_sin, deriv_christoffel_ph_thph,
    deriv_christoffel_r_tt', deriv_christoffel_r_tt, deriv_christoffel_t_rt,
    deriv_christoffel_r_rr, deriv_christoffel_ph_rph, deriv_mul_lapseSq,
    deriv_christoffel_ph_rph_th, hRc, hr, h, hA, hsin] <;> try ring

/-- The component `(2, 3)` of the Ricci tensor vanishes: the interior is
spherically symmetric and static, so the source is diagonal. -/
lemma ricci_thph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ricci Rc Ra t r θ φ 2 3 = 0 := by
  simp [ricci, Fin.sum_univ_four, christoffelDeriv,
    christoffel_r_tt, christoffel_t_tr', christoffel_t_rt', christoffel_r_rr,
    christoffel_r_thth, christoffel_th_rth, christoffel_th_thr, christoffel_r_phph,
    christoffel_th_phph, christoffel_ph_rph, christoffel_ph_phr, christoffel_ph_thph,
    christoffel_ph_phth, christoffel_th_thph, christoffel_ph_phph,
    christoffel_ph_thth, christoffel_t_tt,
    christoffel_t_tht, christoffel_r_thr, christoffel_t_thth, christoffel_th_thth,
    christoffel_0_02, christoffel_0_03, christoffel_1_10, christoffel_1_12, christoffel_1_13,
    christoffel_2_20, christoffel_3_30, christoffel_0_21, christoffel_0_23, christoffel_1_20,
    christoffel_1_23, christoffel_3_20, christoffel_3_21, christoffel_2_00, christoffel_3_00,
    christoffel_1_01, christoffel_1_02, christoffel_1_03, christoffel_2_01, christoffel_2_02,
    christoffel_2_03, christoffel_3_01, christoffel_3_02, christoffel_3_03, christoffel_0_11,
    christoffel_2_11, christoffel_3_11, christoffel_2_10, christoffel_0_12, christoffel_3_10,
    christoffel_0_13, christoffel_3_12, christoffel_2_13, christoffel_0_33, christoffel_0_30,
    christoffel_0_31, christoffel_0_32, christoffel_1_30, christoffel_1_31, christoffel_1_32,
    christoffel_2_30, christoffel_2_31, christoffel_2_32, deriv_sq_lapseCoeff,
    deriv_neg_sq_lapseCoeff, deriv_metric_rr, deriv_metric_thth, deriv_metric_phph,
    deriv_metric_phph_th, deriv_christoffel_r_thth, deriv_christoffel_th_rth,
    deriv_christoffel_th_phph_th, deriv_cos_div_sin, deriv_christoffel_ph_thph,
    deriv_christoffel_r_tt', deriv_christoffel_r_tt, deriv_christoffel_t_rt,
    deriv_christoffel_r_rr, deriv_christoffel_ph_rph, deriv_mul_lapseSq,
    deriv_christoffel_ph_rph_th, hRc, hr, h, hA, hsin] <;> try ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- Off the diagonal the Ricci tensor vanishes: the interior is static and
spherically symmetric, so every mixed component cancels, in either order. -/
lemma ricci_eq_zero (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    ricci Rc Ra t r θ φ i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (simp [ricci, Fin.sum_univ_four, christoffelDeriv,
    christoffel_symm, deriv_christoffel_ph_rph_th,
      deriv_christoffel_ph_thph_r,
    deriv_christoffel_t_rt_th, christoffel_0_02,
    christoffel_0_03, christoffel_0_11,
    christoffel_0_12, christoffel_0_13,
    christoffel_0_21, christoffel_0_23,
    christoffel_0_30, christoffel_0_31,
    christoffel_0_32, christoffel_0_33,
    christoffel_1_01, christoffel_1_02,
    christoffel_1_03, christoffel_1_10,
    christoffel_1_12, christoffel_1_13,
    christoffel_1_20, christoffel_1_23,
    christoffel_1_30, christoffel_1_31,
    christoffel_1_32, christoffel_2_00,
    christoffel_2_01, christoffel_2_02,
    christoffel_2_03, christoffel_2_10,
    christoffel_2_11, christoffel_2_13,
    christoffel_2_20, christoffel_2_30,
    christoffel_2_31, christoffel_2_32,
    christoffel_3_00, christoffel_3_01,
    christoffel_3_02, christoffel_3_03,
    christoffel_3_10, christoffel_3_11,
    christoffel_3_12, christoffel_3_20,
    christoffel_3_21, christoffel_3_30,
    christoffel_ph_phph, christoffel_ph_rph,
    christoffel_ph_thph, christoffel_ph_thth,
    christoffel_r_phph, christoffel_r_rr,
    christoffel_r_thr, christoffel_r_thth,
    christoffel_r_tt, christoffel_t_tht,
    christoffel_t_thth, christoffel_t_tr,
    christoffel_t_tt, christoffel_th_phph,
    christoffel_th_rth, christoffel_th_thph,
    christoffel_th_thth, hRc, hr, h, hA, hsin] <;> ring)

/-! ### B.10. The Einstein tensor -/

/-- The Ricci scalar, contracted with the inverse metric of A.1. -/
def ricciScalar (Rc Ra t r θ φ : ℝ) : ℝ :=
  -ricci Rc Ra t r θ φ 0 0 / lapseCoeff Rc Ra r ^ 2
    + lapseSq Rc r * ricci Rc Ra t r θ φ 1 1
    + ricci Rc Ra t r θ φ 2 2 / r ^ 2
    + ricci Rc Ra t r θ φ 3 3 / (r ^ 2 * Real.sin θ ^ 2)

/-- The Einstein tensor `G_{μν} = R_{μν} - ½ R g_{μν}`. -/
def einstein (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  ricci Rc Ra t r θ φ i j
    - 1 / 2 * interiorMetric Rc Ra t r θ φ i j * ricciScalar Rc Ra t r θ φ

/-- `R = 6/R_c² - 3√a/(A R_c²)`: the three diagonal components contribute
`2/R_c²` each, and the radial and angular ones bring `√a/A`. -/
lemma ricciScalar_eq (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    ricciScalar Rc Ra t r θ φ
      = 6 / Rc ^ 2 - 3 * Real.sqrt (lapseSq Rc r) / (lapseCoeff Rc Ra r * Rc ^ 2) := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (lapseSq Rc r) * Real.sqrt (lapseSq Rc r) = lapseSq Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  simp only [ricciScalar, ricci_tt Rc Ra t r θ φ hRc hr h hA hsin,
    ricci_rr Rc Ra t r θ φ hRc hr h hA hsin,
    ricci_thth Rc Ra t r θ φ hRc hr h hA hsin,
    ricci_phph Rc Ra t r θ φ hRc hr h hA hsin, lapseCoeffPrime]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- The `(t,t)` component of the Einstein tensor is `3A²/R_c²`, so
`8πρ = -G^t_t = 3/R_c²` is the constant density `3/(8πR_c²)`: the density
field equation of the incompressible interior. -/
lemma einstein_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 0 0 = 3 * lapseCoeff Rc Ra r ^ 2 / Rc ^ 2 := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (lapseSq Rc r) * Real.sqrt (lapseSq Rc r) = lapseSq Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  have hg : interiorMetric Rc Ra t r θ φ 0 0 = -(lapseCoeff Rc Ra r ^ 2) := by
    simp [interiorMetric]
  simp only [einstein, hg, ricciScalar_eq Rc Ra t r θ φ hRc hr h hA hsin,
    ricci_tt Rc Ra t r θ φ hRc hr h hA hsin]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- The `(r,r)` component of the Einstein tensor is `(√a/A - 1)/(R_c² a)`, so
`8πp = G^r_r = (√a/A - 1)/R_c²`. Since `A = √a` at `r = Ra`, the pressure
vanishes there, and it is positive inside. -/
lemma einstein_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 1 1
      = (Real.sqrt (lapseSq Rc r) / lapseCoeff Rc Ra r - 1) / (Rc ^ 2 * lapseSq Rc r) := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (lapseSq Rc r) * Real.sqrt (lapseSq Rc r) = lapseSq Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  have hg : interiorMetric Rc Ra t r θ φ 1 1 = (lapseSq Rc r)⁻¹ := by
    simp [interiorMetric, lapseSq]
  simp only [einstein, hg, ricciScalar_eq Rc Ra t r θ φ hRc hr h hA hsin,
    ricci_rr Rc Ra t r θ φ hRc hr h hA hsin]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- The `(θ,θ)` component of the Einstein tensor is `r²(√a/A - 1)/R_c²`, which is
`8πp r²` for the same pressure the radial component gives: the angular and
radial field equations agree, which is hydrostatic balance. -/
lemma einstein_thth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 2 2
      = (Real.sqrt (lapseSq Rc r) / lapseCoeff Rc Ra r - 1) * r ^ 2 / Rc ^ 2 := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (lapseSq Rc r) * Real.sqrt (lapseSq Rc r) = lapseSq Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  have hg : interiorMetric Rc Ra t r θ φ 2 2 = r ^ 2 := by
    simp [interiorMetric]
  simp only [einstein, hg, ricciScalar_eq Rc Ra t r θ φ hRc hr h hA hsin,
    ricci_thth Rc Ra t r θ φ hRc hr h hA hsin]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- The `(φ,φ)` component is `sin²θ` times the `(θ,θ)` one, as the symmetry of
the metric forces. -/
lemma einstein_phph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 3 3
      = Real.sin θ ^ 2 * ((Real.sqrt (lapseSq Rc r) / lapseCoeff Rc Ra r - 1)
          * r ^ 2 / Rc ^ 2) := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (lapseSq Rc r) * Real.sqrt (lapseSq Rc r) = lapseSq Rc r :=
    Real.mul_self_sqrt (le_of_lt h)
  have hg : interiorMetric Rc Ra t r θ φ 3 3 = r ^ 2 * Real.sin θ ^ 2 := by
    simp [interiorMetric]
  simp only [einstein, hg, ricciScalar_eq Rc Ra t r θ φ hRc hr h hA hsin,
    ricci_phph Rc Ra t r θ φ hRc hr h hA hsin, lapseCoeffPrime]
  field_simp [hRc, hr, ne_of_gt h, hs0, hA, hsin] <;> ring_nf <;> nlinarith [ha, h]

/-- At `r = Ra` the lapse coefficient equals `√a`, so the pressure vanishes
there: the interior joins the vacuum exterior with zero pressure, which is what
fixes the surface radius. -/
lemma einstein_rr_surface (Rc Ra t φ : ℝ) (hRc : Rc ≠ 0) (hRa : Ra ≠ 0)
    (h : 0 < lapseSq Rc Ra) (hA : lapseCoeff Rc Ra Ra ≠ 0) :
    einstein Rc Ra t Ra (Real.pi / 2) φ 1 1 = 0 := by
  rw [einstein_rr Rc Ra t Ra (Real.pi / 2) φ hRc hRa h hA (by simp)]
  have hAeq : lapseCoeff Rc Ra Ra = Real.sqrt (lapseSq Rc Ra) := by
    simp [lapseCoeff, lapseSq]
    ring
  rw [hAeq]
  have hs0 : Real.sqrt (lapseSq Rc Ra) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  field_simp
  ring

/-! ### B.11. The field equations

With the density and the pressure read off the components above, the four
independent components of `G` are `8π` times those of the stress-energy tensor
of a perfect fluid at rest in these coordinates, and the six mixed components
vanish on both sides. That is `G = 8πT` componentwise for the interior. -/

/-- The density of the incompressible interior, `ρ = 3/(8πR_c²)`. -/
def interiorDensity (Rc : ℝ) : ℝ := 3 / (8 * Real.pi * Rc ^ 2)

/-- The pressure, `p = (√a/A - 1)/(8πR_c²)`, which vanishes at `r = Ra`. -/
def interiorPressure (Rc Ra r : ℝ) : ℝ :=
  (Real.sqrt (lapseSq Rc r) / lapseCoeff Rc Ra r - 1) / (8 * Real.pi * Rc ^ 2)

/-- The four-velocity of the fluid at rest in the areal coordinates, `u_t = -A`
and the other components zero. -/
def interiorFourVelocity (Rc Ra r : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then -lapseCoeff Rc Ra r else 0

/-- The stress-energy tensor `T_{ij} = (ρ + p) u_i u_j + p g_{ij}` of that fluid. -/
def interiorStressEnergy (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  (interiorDensity Rc + interiorPressure Rc Ra r)
      * interiorFourVelocity Rc Ra r i * interiorFourVelocity Rc Ra r j
    + interiorPressure Rc Ra r * interiorMetric Rc Ra t r θ φ i j

/-- `T_tt = ρ A²`. -/
lemma interiorStressEnergy_tt (Rc Ra t r θ φ : ℝ) (hA : lapseCoeff Rc Ra r ≠ 0) :
    interiorStressEnergy Rc Ra t r θ φ 0 0
      = interiorDensity Rc * lapseCoeff Rc Ra r ^ 2 := by
  simp [interiorStressEnergy, interiorFourVelocity, interiorMetric]
  field_simp [Real.pi_ne_zero] <;> ring

/-- `T_rr = p/a`. -/
lemma interiorStressEnergy_rr (Rc Ra t r θ φ : ℝ) (h : lapseSq Rc r ≠ 0) :
    interiorStressEnergy Rc Ra t r θ φ 1 1
      = interiorPressure Rc Ra r / lapseSq Rc r := by
  simp [interiorStressEnergy, interiorFourVelocity, interiorMetric, lapseSq]
  field_simp [Real.pi_ne_zero] <;> ring

/-- `T_θθ = p r²`. -/
lemma interiorStressEnergy_thth (Rc Ra t r θ φ : ℝ) :
    interiorStressEnergy Rc Ra t r θ φ 2 2
      = interiorPressure Rc Ra r * r ^ 2 := by
  simp [interiorStressEnergy, interiorFourVelocity, interiorMetric]

/-- `T_φφ = p r² sin²θ`. -/
lemma interiorStressEnergy_phph (Rc Ra t r θ φ : ℝ) :
    interiorStressEnergy Rc Ra t r θ φ 3 3
      = interiorPressure Rc Ra r * (r ^ 2 * Real.sin θ ^ 2) := by
  simp [interiorStressEnergy, interiorFourVelocity, interiorMetric]

/-- The `(t,t)` field equation `G_tt = 8πT_tt`. -/
lemma einstein_field_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 0 0
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 0 0 := by
  rw [einstein_tt Rc Ra t r θ φ hRc hr h hA hsin,
    interiorStressEnergy_tt Rc Ra t r θ φ hA]
  simp only [interiorDensity]
  field_simp [Real.pi_ne_zero] <;> ring

/-- The `(r,r)` field equation `G_rr = 8πT_rr`. -/
lemma einstein_field_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 1 1
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 1 1 := by
  have hne : lapseSq Rc r ≠ 0 := ne_of_gt h
  rw [einstein_rr Rc Ra t r θ φ hRc hr h hA hsin,
    interiorStressEnergy_rr Rc Ra t r θ φ hne]
  simp only [interiorPressure]
  field_simp [Real.pi_ne_zero] <;> ring

/-- The `(θ,θ)` field equation `G_θθ = 8πT_θθ`; this is the separate equation
that the pressure must satisfy, and it gives the same pressure. -/
lemma einstein_field_thth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 2 2
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 2 2 := by
  rw [einstein_thth Rc Ra t r θ φ hRc hr h hA hsin,
    interiorStressEnergy_thth Rc Ra t r θ φ]
  simp only [interiorPressure]
  field_simp [Real.pi_ne_zero] <;> ring

/-- The `(φ,φ)` field equation `G_φφ = 8πT_φφ`. -/
lemma einstein_field_phph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 3 3
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 3 3 := by
  rw [einstein_phph Rc Ra t r θ φ hRc hr h hA hsin,
    interiorStressEnergy_phph Rc Ra t r θ φ]
  simp only [interiorPressure]
  field_simp [Real.pi_ne_zero] <;> ring

/-- The mixed field equations: both sides vanish, since the fluid is at rest
and the metric is diagonal. -/

lemma einstein_field_tr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 0 1
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 0 1 := by
  simp [einstein, interiorMetric, interiorStressEnergy, interiorFourVelocity,
    ricci_tr Rc Ra t r θ φ hRc hr h hA hsin]

lemma einstein_field_tth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 0 2
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 0 2 := by
  simp [einstein, interiorMetric, interiorStressEnergy, interiorFourVelocity,
    ricci_tth Rc Ra t r θ φ hRc hr h hA hsin]

lemma einstein_field_tph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 0 3
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 0 3 := by
  simp [einstein, interiorMetric, interiorStressEnergy, interiorFourVelocity,
    ricci_tph Rc Ra t r θ φ hRc hr h hA hsin]

lemma einstein_field_rth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 1 2
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 1 2 := by
  simp [einstein, interiorMetric, interiorStressEnergy, interiorFourVelocity,
    ricci_rth Rc Ra t r θ φ hRc hr h hA hsin]

lemma einstein_field_rph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 1 3
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 1 3 := by
  simp [einstein, interiorMetric, interiorStressEnergy, interiorFourVelocity,
    ricci_rph Rc Ra t r θ φ hRc hr h hA hsin]

lemma einstein_field_thph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    einstein Rc Ra t r θ φ 2 3
      = 8 * Real.pi * interiorStressEnergy Rc Ra t r θ φ 2 3 := by
  simp [einstein, interiorMetric, interiorStressEnergy, interiorFourVelocity,
    ricci_thph Rc Ra t r θ φ hRc hr h hA hsin]

/-! ### B.12. Hydrostatic equilibrium

The two field equations are not independent; the angular one and the radial one
differ by the conservation of the stress-energy tensor, which for a fluid at rest
says that the pressure gradient balances the weight:

`p' = -(ρ + p) A'/A`.

This is the equation of hydrostatic equilibrium, and here it is a consequence of
the two functions rather than an assumption about them. -/

/-- The derivative of `√a/A`, the only `r`-dependent factor of the pressure. -/
lemma deriv_sqrt_div_lapseCoeff (Rc Ra r : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < lapseSq Rc r)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    deriv (fun s : ℝ => Real.sqrt (lapseSq Rc s)
        / lapseCoeff Rc Ra s) r
      = ((-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r)))
            * lapseCoeff Rc Ra r
          - Real.sqrt (lapseSq Rc r)
            * lapseCoeffPrime Rc r)
        / lapseCoeff Rc Ra r ^ 2 := by
  have hs := hasDerivAt_sqrt_lapseSq Rc r hRc h
  have hAs := hasDerivAt_lapseCoeff' Rc Ra r hRc h
  exact (hs.div hAs hA).deriv

/-- The pressure has derivative `-(ρ + p) A'/A`: hydrostatic equilibrium in the
form a chain rule can consume. -/
lemma hasDerivAt_interiorPressure (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    HasDerivAt (fun s : ℝ => interiorPressure Rc Ra s)
      (-(interiorDensity Rc + interiorPressure Rc Ra r)
        * lapseCoeffPrime Rc r
        / lapseCoeff Rc Ra r) r := by
  have hs0 : Real.sqrt (lapseSq Rc r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : Real.sqrt (lapseSq Rc r) * Real.sqrt (lapseSq Rc r)
      = lapseSq Rc r := Real.mul_self_sqrt (le_of_lt h)
  have hs := hasDerivAt_sqrt_lapseSq Rc r hRc h
  have hAs := hasDerivAt_lapseCoeff' Rc Ra r hRc h
  have hp : HasDerivAt
      (fun s : ℝ => (Real.sqrt (lapseSq Rc s)
          / lapseCoeff Rc Ra s - 1) / (8 * Real.pi * Rc ^ 2))
      ((((-r / (Rc ^ 2 * Real.sqrt (lapseSq Rc r)))
            * lapseCoeff Rc Ra r
          - Real.sqrt (lapseSq Rc r)
            * lapseCoeffPrime Rc r)
        / lapseCoeff Rc Ra r ^ 2)
        / (8 * Real.pi * Rc ^ 2)) r :=
    ((hs.div hAs hA).sub_const 1).div_const (8 * Real.pi * Rc ^ 2)
  have hfun : (fun s : ℝ => interiorPressure Rc Ra s)
      = fun s => (Real.sqrt (lapseSq Rc s)
            / lapseCoeff Rc Ra s - 1) / (8 * Real.pi * Rc ^ 2) := by
    funext s
    simp only [interiorPressure]
  rw [hfun]
  convert hp using 1
  simp only [interiorPressure, interiorDensity,
    lapseCoeffPrime]
  field_simp [Real.pi_ne_zero, hs0, hA, hRc, hr] <;> ring_nf <;> nlinarith [ha, h]

/-- Hydrostatic equilibrium: `p' = -(ρ + p) A'/A`. -/
lemma hydrostatic (Rc Ra r : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    deriv (fun s : ℝ => interiorPressure Rc Ra s) r
      = -(interiorDensity Rc + interiorPressure Rc Ra r)
          * lapseCoeffPrime Rc r
          / lapseCoeff Rc Ra r :=
  (hasDerivAt_interiorPressure Rc Ra r hRc hr h hA).deriv

/-- At `r = Ra` the lapse coefficient equals `√a`, so the pressure vanishes
there: the interior joins the vacuum exterior with zero pressure, which is what
fixes the surface radius. -/
lemma interiorPressure_zero_at_surface (Rc Ra : ℝ) (hRc : Rc ≠ 0)
    (h : 0 < lapseSq Rc Ra)
    (hA : lapseCoeff Rc Ra Ra ≠ 0) :
    interiorPressure Rc Ra Ra = 0 := by
  have hAeq : lapseCoeff Rc Ra Ra
      = Real.sqrt (lapseSq Rc Ra) := by
    simp [lapseCoeff, lapseSq]
    ring
  have hs0 : Real.sqrt (lapseSq Rc Ra) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  simp only [interiorPressure]
  rw [hAeq]
  field_simp [Real.pi_ne_zero, hs0]
  ring

/-! ### B.13. The pressure inside the sphere

The pressure vanishes at the surface and is positive inside it, and it decreases
outward — the fluid is held up by its own pressure gradient. Positivity needs one
condition on the radius, `9 (1 - Ra²/Rc²) > 1`: the central pressure is positive
exactly when the sphere is not too compact, since `A` at the centre is
`(3√a_a - 1)/2`. The sphere cannot be arbitrarily dense at fixed curvature radius.

The lapse coefficient rises from that central value to `√a_a` at the surface
while `√a` falls from `1` to `√a_a`, so `√a/A` exceeds `1` throughout the
interior: that is the pressure, and the ratio falls as `A` grows. -/

/-- The lapse coefficient stays below `√a` strictly inside the sphere. -/
lemma lapseCoeff_lt_sqrt (Rc Ra r : ℝ) (hRc : 0 < Rc) (hRa : 0 < Ra)
    (hRaRc : Ra < Rc) (hr : 0 ≤ r) (hrRa : r < Ra) :
    lapseCoeff Rc Ra r < Real.sqrt (lapseSq Rc r) := by
  have hR2 : 0 < Rc ^ 2 := pow_pos hRc 2
  have hr2 : r ^ 2 < Ra ^ 2 := by nlinarith
  have hRa2 : Ra ^ 2 < Rc ^ 2 := by nlinarith
  have h1 : 0 ≤ 1 - Ra ^ 2 / Rc ^ 2 := by
    have : Ra ^ 2 / Rc ^ 2 < 1 := (div_lt_one hR2).2 hRa2
    linarith
  have h2 : 1 - Ra ^ 2 / Rc ^ 2 < 1 - r ^ 2 / Rc ^ 2 := by
    have : r ^ 2 / Rc ^ 2 < Ra ^ 2 / Rc ^ 2 := div_lt_div_of_pos_right hr2 hR2
    linarith
  have hs := Real.sqrt_lt_sqrt h1 h2
  simp only [lapseCoeff, lapseSq]
  linarith

/-- The lapse coefficient is positive inside the sphere, provided the central
pressure is positive. -/
lemma lapseCoeff_pos (Rc Ra r : ℝ) (hRc : 0 < Rc)
    (hcentral : 1 < 9 * (1 - Ra ^ 2 / Rc ^ 2)) (hr : 0 ≤ r) (hrRa : r < Ra) :
    0 < lapseCoeff Rc Ra r := by
  have hR2 : 0 < Rc ^ 2 := pow_pos hRc 2
  have hsq : Real.sqrt (1 - r ^ 2 / Rc ^ 2) ≤ 1 := by
    refine (Real.sqrt_le_one).2 ?_
    have : 0 ≤ r ^ 2 / Rc ^ 2 := by positivity
    linarith
  have hsa : 1 / 3 < Real.sqrt (1 - Ra ^ 2 / Rc ^ 2) :=
    (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  simp only [lapseCoeff]
  linarith

/-- The density of the interior is positive. -/
lemma interiorDensity_pos (Rc : ℝ) (hRc : 0 < Rc) : 0 < interiorDensity Rc := by
  have hR2 : 0 < Rc ^ 2 := pow_pos hRc 2
  have : 0 < 8 * Real.pi * Rc ^ 2 := by positivity
  simp only [interiorDensity]
  exact div_pos (by norm_num) this

/-- The pressure is positive inside the sphere, provided the central pressure is
positive. -/
lemma interiorPressure_pos (Rc Ra r : ℝ) (hRc : 0 < Rc) (hRa : 0 < Ra)
    (hRaRc : Ra < Rc) (hcentral : 1 < 9 * (1 - Ra ^ 2 / Rc ^ 2)) (hr : 0 ≤ r)
    (hrRa : r < Ra) : 0 < interiorPressure Rc Ra r := by
  have hA := lapseCoeff_pos Rc Ra r hRc hcentral hr hrRa
  have hlt := lapseCoeff_lt_sqrt Rc Ra r hRc hRa hRaRc hr hrRa
  have hnum : 0 < Real.sqrt (lapseSq Rc r)
      - lapseCoeff Rc Ra r := by linarith
  have hden : 0 < 8 * Real.pi * Rc ^ 2 := by positivity
  have hq : 0 < Real.sqrt (lapseSq Rc r)
      / lapseCoeff Rc Ra r - 1 := by
    have hsub : (Real.sqrt (lapseSq Rc r) - lapseCoeff Rc Ra r)
        / lapseCoeff Rc Ra r
        = Real.sqrt (lapseSq Rc r) / lapseCoeff Rc Ra r - 1 := by
      rw [sub_div]
      field_simp
    rw [← hsub]
    exact div_pos hnum hA
  simp only [interiorPressure]
  exact div_pos hq hden

/-- The radial derivative of the pressure is negative inside the sphere: the
pressure decreases outward. -/
lemma deriv_interiorPressure_neg (Rc Ra r : ℝ) (hRc : 0 < Rc) (hRa : 0 < Ra)
    (hRaRc : Ra < Rc) (hcentral : 1 < 9 * (1 - Ra ^ 2 / Rc ^ 2)) (hr : 0 < r)
    (hrRa : r < Ra) : deriv (fun s : ℝ => interiorPressure Rc Ra s) r < 0 := by
  have hA := lapseCoeff_pos Rc Ra r hRc hcentral (le_of_lt hr) hrRa
  have ha : 0 < lapseSq Rc r := by
    have hR2 : 0 < Rc ^ 2 := pow_pos hRc 2
    have hRa2 : Ra ^ 2 < Rc ^ 2 := by nlinarith
    have : r ^ 2 / Rc ^ 2 < 1 := (div_lt_one hR2).2 (by nlinarith)
    simp only [lapseSq]
    linarith
  have hAp : 0 < lapseCoeffPrime Rc r := by
    have hs : 0 < Real.sqrt (lapseSq Rc r) := Real.sqrt_pos.2 ha
    simp only [lapseCoeffPrime]
    positivity
  have hrp : 0 < interiorDensity Rc + interiorPressure Rc Ra r := by
    have h1 := interiorDensity_pos Rc hRc
    have h2 := interiorPressure_pos Rc Ra r hRc hRa hRaRc hcentral (le_of_lt hr) hrRa
    linarith
  rw [hydrostatic Rc Ra r (ne_of_gt hRc) (ne_of_gt hr) ha (ne_of_gt hA)]
  calc -(interiorDensity Rc + interiorPressure Rc Ra r)
        * lapseCoeffPrime Rc r / lapseCoeff Rc Ra r
      = -((interiorDensity Rc + interiorPressure Rc Ra r)
          * lapseCoeffPrime Rc r / lapseCoeff Rc Ra r) := by
        ring
    _ < 0 := neg_lt_zero.mpr (div_pos (mul_pos hrp hAp) hA)

/-- At the centre `√a = 1`, so the pressure is `ρ (1 - A(0))/(3 A(0))`: the
central pressure is fixed by the central lapse coefficient, and it is positive
exactly when `A(0) > 0`, that is when `9 (1 - Ra²/Rc²) > 1`. -/
lemma interiorPressure_centre (Rc Ra : ℝ) (hRc : 0 < Rc)
    (hA0 : lapseCoeff Rc Ra 0 ≠ 0) :
    interiorPressure Rc Ra 0
      = interiorDensity Rc * (1 - lapseCoeff Rc Ra 0)
          / (3 * lapseCoeff Rc Ra 0) := by
  have h1 : lapseSq Rc 0 = 1 := by
    simp [lapseSq]
  simp only [interiorPressure, interiorDensity, h1, Real.sqrt_one]
  field_simp [Real.pi_ne_zero, hA0]

/-! ### B.14. The inverse metric entries -/

/-- `g^{tt} = -1/A²`. -/
lemma interiorMetricInv_tt (Rc Ra t r θ φ : ℝ) :
    interiorMetricInv Rc Ra t r θ φ 0 0
      = -((lapseCoeff Rc Ra r) ^ 2)⁻¹ := by
  simp [interiorMetricInv]

/-- `g^{rr} = 1 - r²/Rc²`. -/
lemma interiorMetricInv_rr (Rc Ra t r θ φ : ℝ) :
    interiorMetricInv Rc Ra t r θ φ 1 1 = 1 - r ^ 2 / Rc ^ 2 := by
  simp [interiorMetricInv]

/-- `g^{θθ} = r⁻²`. -/
lemma interiorMetricInv_thth (Rc Ra t r θ φ : ℝ) :
    interiorMetricInv Rc Ra t r θ φ 2 2 = (r ^ 2)⁻¹ := by
  simp [interiorMetricInv]

/-- `g^{φφ} = (r² sin²θ)⁻¹`. -/
lemma interiorMetricInv_phph (Rc Ra t r θ φ : ℝ) :
    interiorMetricInv Rc Ra t r θ φ 3 3 = (r ^ 2 * Real.sin θ ^ 2)⁻¹ := by
  simp [interiorMetricInv]

/-- The inverse metric is diagonal. -/
lemma interiorMetricInv_eq_zero (Rc Ra t r θ φ : ℝ) {i j : Fin 4} (h : i ≠ j) :
    interiorMetricInv Rc Ra t r θ φ i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [interiorMetricInv]

/-! ## C. The stress-energy tensor with upper indices -/

/-- The four-velocity of the fluid at rest with an upper index: `u^t = 1/A`,
because `u_t = -A` and `g^{tt} = -1/A²`. -/
noncomputable def velocityUp (Rc Ra r : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then (lapseCoeff Rc Ra r)⁻¹ else 0

/-- `u^t = 1/A`. -/
lemma velocityUp_zero (Rc Ra r : ℝ) :
    velocityUp Rc Ra r 0 = (lapseCoeff Rc Ra r)⁻¹ := by
  simp [velocityUp]

/-- `u^i = 0` for the spatial indices. -/
lemma velocityUp_eq_zero (Rc Ra r : ℝ) {i : Fin 4} (h : i ≠ 0) :
    velocityUp Rc Ra r i = 0 := by
  simp [velocityUp, h]

/-- The stress-energy tensor of the fluid with upper indices,
`T^{ij} = (ρ + p) u^i u^j + p g^{ij}`. -/
noncomputable def stressEnergyUp (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  (interiorDensity Rc + interiorPressure Rc Ra r)
      * velocityUp Rc Ra r i * velocityUp Rc Ra r j
    + interiorPressure Rc Ra r * interiorMetricInv Rc Ra t r θ φ i j

/-! ### C.1. Its components -/

/-- `T^{tt} = ρ/A²`. -/
lemma stressEnergyUp_tt (Rc Ra t r θ φ : ℝ)
    (hA : lapseCoeff Rc Ra r ≠ 0) :
    stressEnergyUp Rc Ra t r θ φ 0 0
      = interiorDensity Rc / lapseCoeff Rc Ra r ^ 2 := by
  have hA2 : lapseCoeff Rc Ra r ^ 2 ≠ 0 := pow_ne_zero 2 hA
  simp only [stressEnergyUp, velocityUp_zero,
    interiorMetricInv_tt]
  field_simp
  ring

/-- `T^{rr} = p (1 - r²/Rc²)`. -/
lemma stressEnergyUp_rr (Rc Ra t r θ φ : ℝ) :
    stressEnergyUp Rc Ra t r θ φ 1 1
      = interiorPressure Rc Ra r * (1 - r ^ 2 / Rc ^ 2) := by
  simp [stressEnergyUp, velocityUp, interiorMetricInv]

/-- `T^{θθ} = p/r²`. -/
lemma stressEnergyUp_thth (Rc Ra t r θ φ : ℝ) :
    stressEnergyUp Rc Ra t r θ φ 2 2
      = interiorPressure Rc Ra r * (r ^ 2)⁻¹ := by
  simp [stressEnergyUp, velocityUp, interiorMetricInv]

/-- `T^{φφ} = p/(r² sin²θ)`. -/
lemma stressEnergyUp_phph (Rc Ra t r θ φ : ℝ) :
    stressEnergyUp Rc Ra t r θ φ 3 3
      = interiorPressure Rc Ra r * (r ^ 2 * Real.sin θ ^ 2)⁻¹ := by
  simp [stressEnergyUp, velocityUp, interiorMetricInv]

/-- The stress-energy tensor is diagonal in these coordinates, because the
fluid is at rest. -/
lemma stressEnergyUp_eq_zero (Rc Ra t r θ φ : ℝ) {i j : Fin 4}
    (h : i ≠ j) : stressEnergyUp Rc Ra t r θ φ i j = 0 := by
  have hg : interiorMetricInv Rc Ra t r θ φ i j = 0 :=
    interiorMetricInv_eq_zero Rc Ra t r θ φ h
  rw [stressEnergyUp, hg, mul_zero, add_zero]
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by
      intro h0
      exact h (by rw [hi, h0])
    simp [velocityUp, hi, hj]
  · simp [velocityUp, hi]



open scoped BigOperators

-- The divergence lemmas below were ported from the library, where the simp
-- sets are wider than each step needs; the same applies here.
set_option linter.unusedSimpArgs false

/-! ## D. The coordinate derivative -/

/-- The derivative of a field on the chart in the direction of the coordinate
`μ`: the derivative of the single-variable slice `s ↦ f (update x μ s)` at
`x μ`. -/
noncomputable def coordDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x μ s)) (x μ)

/-- The slice `s ↦ update x μ s` is continuous in `s`. -/
lemma continuous_update_coord (μ : Fin 4) (x : Fin 4 → ℝ) :
    Continuous (Function.update x μ) := by
  rw [continuous_pi_iff]
  intro k
  by_cases hk : k = μ
  · subst hk
    have hid : (fun a : ℝ => Function.update x k a k) = id := by
      funext a
      simp [Function.update]
    rw [hid]
    exact continuous_id
  · have hconst : (fun a : ℝ => Function.update x μ a k) = fun _ => x k := by
      funext a
      simp [Function.update, hk]
    rw [hconst]
    exact continuous_const

/-- A coordinate derivative of a constant slice vanishes. -/
lemma coordDeriv_const_slice (μ : Fin 4) {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (c : ℝ)
    (h : ∀ s, f (Function.update x μ s) = c) : coordDeriv μ f x = 0 := by
  unfold coordDeriv
  rw [funext h]
  simp

/-- The coordinate derivative is the derivative of the slice. -/
lemma coordDeriv_of_hasDerivAt (μ : Fin 4) {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {d : ℝ}
    (h : HasDerivAt (fun s : ℝ => f (Function.update x μ s)) d (x μ)) :
    coordDeriv μ f x = d := by
  unfold coordDeriv
  exact h.deriv

/-- The coordinate derivative is linear in a constant factor. -/
lemma coordDeriv_const_mul (μ : Fin 4) (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    coordDeriv μ (fun y => c * f y) x = c * coordDeriv μ f x := by
  unfold coordDeriv
  rw [deriv_const_mul_field]

/-- The coordinate derivative only sees a neighbourhood of the point. -/
lemma coordDeriv_congr_nhds (μ : Fin 4) {f g : (Fin 4 → ℝ) → ℝ} (x : Fin 4 → ℝ)
    (hfg : f =ᶠ[nhds x] g) : coordDeriv μ f x = coordDeriv μ g x := by
  have htend : Filter.Tendsto (Function.update x μ) (nhds (x μ)) (nhds x) := by
    simpa [Function.update_eq_self] using (continuous_update_coord μ x).tendsto (x μ)
  have hslice : (fun s : ℝ => f (Function.update x μ s)) =ᶠ[nhds (x μ)]
      fun s : ℝ => g (Function.update x μ s) :=
    hfg.comp_tendsto htend
  unfold coordDeriv
  exact hslice.deriv_eq

/-! ## E. The coordinate divergence -/

/-- The raised stress-energy tensor as a field on the coordinate chart. -/
noncomputable def stressEnergyUpChart (Rc Ra : ℝ) (x : Fin 4 → ℝ)
    (i j : Fin 4) : ℝ :=
  stressEnergyUp Rc Ra (x 0) (x 1) (x 2) (x 3) i j

/-- The coordinate divergence `∇_μ T^{μν}` of a tensor field with a given
connection, `∂_μ T^{μν} + Γ^μ_{μλ} T^{λν} + Γ^ν_{μλ} T^{μλ}`, with the partial
derivatives taken with `coordDeriv`. -/
noncomputable def chartDivergence (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  (∑ μ : Fin 4, coordDeriv μ (fun y => T y μ ν) x)
    + (∑ μ : Fin 4, ∑ k : Fin 4, Γ μ μ k * T x k ν)
    + (∑ μ : Fin 4, ∑ k : Fin 4, Γ ν μ k * T x μ k)

/-- The divergence is linear in the tensor field. -/
lemma chartDivergence_const_mul (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) (c : ℝ) :
    chartDivergence Γ (fun y i j => c * T y i j) x ν
      = c * chartDivergence Γ T x ν := by
  simp only [chartDivergence, coordDeriv_const_mul, mul_add,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]

/-- The coordinate divergence of the raised stress-energy tensor. -/
noncomputable def stressEnergyDivergence (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  chartDivergence (fun i j k => christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) i j k)
    (fun y i j => stressEnergyUpChart Rc Ra y i j) x ν

/-- A field that vanishes identically has zero coordinate derivative. -/
lemma coordDeriv_of_forall_zero {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {μ : Fin 4}
    (h : ∀ y, f y = 0) : coordDeriv μ f x = 0 :=
  coordDeriv_const_slice μ 0 fun _ => h _

/-- A field that does not depend on the coordinate has zero coordinate derivative. -/
lemma coordDeriv_of_const_slice {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {μ : Fin 4}
    (h : ∀ s, f (Function.update x μ s) = f x) : coordDeriv μ f x = 0 :=
  coordDeriv_const_slice μ (f x) h

/-- Because the tensor is diagonal, the second Christoffel sum collapses to a
single term. -/
lemma sum_christoffel_mul (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    (∑ μ : Fin 4, ∑ k : Fin 4,
        christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ k
          * stressEnergyUpChart Rc Ra x k ν)
      = (∑ μ : Fin 4, christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ ν)
          * stressEnergyUpChart Rc Ra x ν ν := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h := Finset.sum_eq_single (s := Finset.univ) (f := fun k : Fin 4 =>
      christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ k
        * stressEnergyUpChart Rc Ra x k ν) ν ?_ ?_
  · rw [h]
  · intro k _ hk
    simp only [stressEnergyUpChart]
    rw [stressEnergyUp_eq_zero Rc Ra (x 0) (x 1) (x 2) (x 3) hk, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ ν) hmem

/-- Because the tensor is diagonal, the third Christoffel sum collapses to one
term per index. -/
lemma sum_christoffel_mul_diag (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    (∑ μ : Fin 4, ∑ k : Fin 4,
        christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ k
          * stressEnergyUpChart Rc Ra x μ k)
      = ∑ μ : Fin 4, christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ μ
          * stressEnergyUpChart Rc Ra x μ μ := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine Finset.sum_eq_single (s := Finset.univ) (f := fun k : Fin 4 =>
    christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ k
      * stressEnergyUpChart Rc Ra x μ k) μ ?_ ?_
  · intro k _ hk
    simp only [stressEnergyUpChart]
    rw [stressEnergyUp_eq_zero Rc Ra (x 0) (x 1) (x 2) (x 3) (Ne.symm hk),
      mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ μ) hmem

/-- The divergence with the two Christoffel sums collapsed against the diagonal
tensor. -/
lemma stressEnergyDivergence_eq (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    stressEnergyDivergence Rc Ra x ν
      = (∑ μ : Fin 4, coordDeriv μ
            (fun y => stressEnergyUpChart Rc Ra y μ ν) x)
        + (∑ μ : Fin 4, christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ ν)
            * stressEnergyUpChart Rc Ra x ν ν
        + ∑ μ : Fin 4, christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ μ
            * stressEnergyUpChart Rc Ra x μ μ := by
  rw [stressEnergyDivergence, chartDivergence, sum_christoffel_mul,
    sum_christoffel_mul_diag]

/-- The time component of the divergence vanishes: the fluid is static. -/
lemma stressEnergyDivergence_zero_t (Rc Ra : ℝ) (x : Fin 4 → ℝ) :
    stressEnergyDivergence Rc Ra x 0 = 0 := by
  rw [stressEnergyDivergence_eq]
  simp [Fin.sum_univ_four, christoffel_t_tt,
    christoffel_1_10, christoffel_2_20,
    christoffel_3_30, christoffel_0_11,
    christoffel_t_thth, christoffel_0_33,
    stressEnergyUpChart, stressEnergyUp,
    velocityUp, interiorMetricInv,
    coordDeriv_of_forall_zero, coordDeriv_of_const_slice, Function.update]

/-- The `θ` component of the divergence vanishes: the `cot θ` of `Γ^φ_{φθ}` is
cancelled by `Γ^θ_{φφ}`. -/
lemma stressEnergyDivergence_zero_th (Rc Ra : ℝ) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hsin : Real.sin (x 2) ≠ 0) :
    stressEnergyDivergence Rc Ra x 2 = 0 := by
  rw [stressEnergyDivergence_eq]
  simp only [Fin.sum_univ_four]
  simp [christoffel_t_tt, christoffel_0_02,
    christoffel_1_12, christoffel_th_thth,
    christoffel_ph_phth, christoffel_2_00,
    christoffel_2_11, christoffel_th_phph,
    stressEnergyUpChart, stressEnergyUp,
    velocityUp, interiorMetricInv,
    coordDeriv_of_forall_zero, coordDeriv_of_const_slice, Function.update,
    hr, hsin]
  field_simp [hr, hsin]
  ring

/-- The `φ` component of the divergence vanishes: nothing depends on `φ` and
`Γ^φ_{θθ}` vanishes. -/
lemma stressEnergyDivergence_zero_ph (Rc Ra : ℝ) (x : Fin 4 → ℝ) :
    stressEnergyDivergence Rc Ra x 3 = 0 := by
  rw [stressEnergyDivergence_eq]
  simp only [Fin.sum_univ_four]
  simp [christoffel_0_03, christoffel_1_13,
    christoffel_th_thph, christoffel_ph_phph,
    christoffel_3_00, christoffel_3_11,
    christoffel_ph_thth,
    stressEnergyUpChart, stressEnergyUp,
    velocityUp, interiorMetricInv,
    coordDeriv_of_forall_zero, coordDeriv_of_const_slice, Function.update]

/-- The radial component of the divergence vanishes: this is hydrostatic
equilibrium, `p' + (ρ + p) A'/A = 0`, written in the index-free form. -/
lemma stressEnergyDivergence_zero_r (Rc Ra : ℝ) (x : Fin 4 → ℝ) (hRc : Rc ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (h : 0 < lapseSq Rc (x 1))
    (hA : lapseCoeff Rc Ra (x 1) ≠ 0) :
    stressEnergyDivergence Rc Ra x 1 = 0 := by
  have ha : Real.sqrt (lapseSq Rc (x 1))
      * Real.sqrt (lapseSq Rc (x 1)) = lapseSq Rc (x 1) :=
    Real.mul_self_sqrt (le_of_lt h)
  have hslice : (fun s : ℝ =>
        stressEnergyUpChart Rc Ra (Function.update x 1 s) 1 1)
      = fun s : ℝ => interiorPressure Rc Ra s * (1 - s ^ 2 / Rc ^ 2) := by
    funext s
    simp [stressEnergyUpChart, stressEnergyUp,
      velocityUp, interiorMetricInv, Function.update]
  have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / Rc ^ 2) (-(2 * x 1) / Rc ^ 2) (x 1) := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * (x 1) ^ 1) (x 1) := hasDerivAt_pow 2 (x 1)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / Rc ^ 2) (2 * (x 1) ^ 1 / Rc ^ 2) (x 1) :=
      h1.div_const (Rc ^ 2)
    have h3 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / Rc ^ 2)
        (0 - 2 * (x 1) ^ 1 / Rc ^ 2) (x 1) :=
      (hasDerivAt_const (c := (1 : ℝ)) (x := x 1)).sub h2
    convert h3 using 1
    ring
  have hprod : HasDerivAt
      (fun s : ℝ => interiorPressure Rc Ra s * (1 - s ^ 2 / Rc ^ 2))
      (-(interiorDensity Rc + interiorPressure Rc Ra (x 1))
          * lapseCoeffPrime Rc (x 1)
          / lapseCoeff Rc Ra (x 1) * (1 - (x 1) ^ 2 / Rc ^ 2)
        + interiorPressure Rc Ra (x 1) * (-(2 * x 1) / Rc ^ 2)) (x 1) :=
    (hasDerivAt_interiorPressure Rc Ra (x 1) hRc hr h hA).mul hsq
  have hcoord : coordDeriv 1
      (fun y => stressEnergyUpChart Rc Ra y 1 1) x
      = -(interiorDensity Rc + interiorPressure Rc Ra (x 1))
          * lapseCoeffPrime Rc (x 1)
          / lapseCoeff Rc Ra (x 1) * (1 - (x 1) ^ 2 / Rc ^ 2)
        + interiorPressure Rc Ra (x 1) * (-(2 * x 1) / Rc ^ 2) := by
    refine coordDeriv_of_hasDerivAt 1 ?_
    exact hslice.symm ▸ hprod
  have hd0 : coordDeriv 0
      (fun y => stressEnergyUpChart Rc Ra y 0 1) x = 0 :=
    coordDeriv_of_forall_zero fun y => by
      simp only [stressEnergyUpChart]
      exact stressEnergyUp_eq_zero Rc Ra (y 0) (y 1) (y 2) (y 3)
        (by decide : (0 : Fin 4) ≠ 1)
  have hd2 : coordDeriv 2
      (fun y => stressEnergyUpChart Rc Ra y 2 1) x = 0 :=
    coordDeriv_of_forall_zero fun y => by
      simp only [stressEnergyUpChart]
      exact stressEnergyUp_eq_zero Rc Ra (y 0) (y 1) (y 2) (y 3)
        (by decide : (2 : Fin 4) ≠ 1)
  have hd3 : coordDeriv 3
      (fun y => stressEnergyUpChart Rc Ra y 3 1) x = 0 :=
    coordDeriv_of_forall_zero fun y => by
      simp only [stressEnergyUpChart]
      exact stressEnergyUp_eq_zero Rc Ra (y 0) (y 1) (y 2) (y 3)
        (by decide : (3 : Fin 4) ≠ 1)
  rw [stressEnergyDivergence_eq, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  rw [hcoord, hd0, hd2, hd3]
  simp only [stressEnergyUpChart]
  rw [stressEnergyUp_tt Rc Ra (x 0) (x 1) (x 2) (x 3) hA,
    stressEnergyUp_rr, stressEnergyUp_thth,
    stressEnergyUp_phph]
  rw [christoffel_t_tr Rc Ra (x 0) (x 1) (x 2) (x 3) hRc h hA,
    christoffel_r_rr Rc Ra (x 0) (x 1) (x 2) (x 3) hRc h,
    christoffel_th_thr Rc Ra (x 0) (x 1) (x 2) (x 3) hr,
    christoffel_ph_phr Rc Ra (x 0) (x 1) (x 2) (x 3) hr hsin,
    christoffel_r_tt Rc Ra (x 0) (x 1) (x 2) (x 3) hRc h,
    christoffel_r_thth Rc Ra (x 0) (x 1) (x 2) (x 3),
    christoffel_r_phph Rc Ra (x 0) (x 1) (x 2) (x 3)]
  have hpos : 0 < 1 - (x 1) ^ 2 / Rc ^ 2 := by
    simpa [lapseSq] using h
  have ha' : Real.sqrt (1 - (x 1) ^ 2 / Rc ^ 2)
      * Real.sqrt (1 - (x 1) ^ 2 / Rc ^ 2) = 1 - (x 1) ^ 2 / Rc ^ 2 := by
    simpa [lapseSq] using ha
  simp only [interiorPressure, interiorDensity, lapseSq,
    lapseCoeffPrime]
  set t := Real.sqrt (1 - (x 1) ^ 2 / Rc ^ 2) with ht
  have ht2 : t ^ 2 = 1 - (x 1) ^ 2 / Rc ^ 2 := by
    rw [pow_two]
    exact ha'
  have ht0 : t ≠ 0 := by
    have htpos : 0 < t := by
      rw [ht]
      exact Real.sqrt_pos.2 hpos
    exact ne_of_gt htpos
  have hRc2 : 0 < Rc ^ 2 := by simpa [pow_two] using mul_self_pos.mpr hRc
  have hx2 : (x 1) ^ 2 < Rc ^ 2 := by
    have hlt : (x 1) ^ 2 / Rc ^ 2 < 1 := by linarith [hpos]
    exact (div_lt_one hRc2).1 hlt
  have hR2 : Rc ^ 2 - (x 1) ^ 2 ≠ 0 := by nlinarith [hx2]
  have hR2' : -(x 1) ^ 2 + Rc ^ 2 ≠ 0 := by
    simpa [sub_eq_add_neg, add_comm] using hR2
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin, hpos, ht0, hR2, hR2']
  ring_nf

/-- The divergence of the interior stress-energy tensor vanishes at every
component: `∇_μ T^{μν} = 0`. Only the radial component carries content, and
there it is hydrostatic equilibrium. -/
lemma stressEnergyDivergence_eq_zero (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4)
    (hRc : Rc ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (h : 0 < lapseSq Rc (x 1))
    (hA : lapseCoeff Rc Ra (x 1) ≠ 0) :
    stressEnergyDivergence Rc Ra x ν = 0 := by
  fin_cases ν
  · exact stressEnergyDivergence_zero_t Rc Ra x
  · exact stressEnergyDivergence_zero_r Rc Ra x hRc hr hsin h hA
  · exact stressEnergyDivergence_zero_th Rc Ra x hr hsin
  · exact stressEnergyDivergence_zero_ph Rc Ra x

/-! ## F. The metric entries and the mixed components of the Einstein tensor

The entries of `interiorMetric`, entry by entry, and the off-diagonal ones
vanish. These are what the Einstein tensor and its raised form need. -/

/-- `g_tt = -A²`. -/
lemma interiorMetric_tt (Rc Ra t r θ φ : ℝ) :
    interiorMetric Rc Ra t r θ φ 0 0
      = -((lapseCoeff Rc Ra r) ^ 2) := by
  simp [interiorMetric]

/-- `g_rr = (1 - r²/Rc²)⁻¹`. -/
lemma interiorMetric_rr (Rc Ra t r θ φ : ℝ) :
    interiorMetric Rc Ra t r θ φ 1 1 = (1 - r ^ 2 / Rc ^ 2)⁻¹ := by
  simp [interiorMetric]

/-- `g_θθ = r²`. -/
lemma interiorMetric_thth (Rc Ra t r θ φ : ℝ) :
    interiorMetric Rc Ra t r θ φ 2 2 = r ^ 2 := by
  simp [interiorMetric]

/-- `g_φφ = r² sin²θ`. -/
lemma interiorMetric_phph (Rc Ra t r θ φ : ℝ) :
    interiorMetric Rc Ra t r θ φ 3 3 = r ^ 2 * Real.sin θ ^ 2 := by
  simp [interiorMetric]

/-- The metric is diagonal. -/
lemma interiorMetric_eq_zero (Rc Ra t r θ φ : ℝ) {i j : Fin 4} (h : i ≠ j) :
    interiorMetric Rc Ra t r θ φ i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [interiorMetric]

/-- The Einstein tensor is diagonal: off the diagonal both the Ricci tensor and
the metric vanish, so the field equations have no mixed component. -/
lemma einstein_eq_zero (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    einstein Rc Ra t r θ φ i j = 0 := by
  simp only [einstein,
    ricci_eq_zero Rc Ra t r θ φ hRc hr h hA hsin hij,
    interiorMetric_eq_zero Rc Ra t r θ φ hij, mul_zero, zero_mul, sub_zero]

/-! ## G. The Einstein tensor with upper indices -/

/-- The Einstein tensor with both indices raised,
`G^{ij} = g^{iα} g^{jβ} G_{αβ}`. -/
noncomputable def einsteinUp (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4,
    interiorMetricInv Rc Ra t r θ φ i α * interiorMetricInv Rc Ra t r θ φ j β
      * einstein Rc Ra t r θ φ α β

/-- With the inverse metric diagonal, the raised tensor on the diagonal is the
square of the inverse entry times the lower component. -/
lemma einsteinUp_diag (Rc Ra t r θ φ : ℝ) (i : Fin 4) :
    einsteinUp Rc Ra t r θ φ i i
      = interiorMetricInv Rc Ra t r θ φ i i * interiorMetricInv Rc Ra t r θ φ i i
          * einstein Rc Ra t r θ φ i i := by
  rw [einsteinUp]
  rw [show (∑ α : Fin 4, ∑ β : Fin 4,
        interiorMetricInv Rc Ra t r θ φ i α * interiorMetricInv Rc Ra t r θ φ i β
          * einstein Rc Ra t r θ φ α β)
      = ∑ β : Fin 4, interiorMetricInv Rc Ra t r θ φ i i
          * interiorMetricInv Rc Ra t r θ φ i β
          * einstein Rc Ra t r θ φ i β from by
    refine Finset.sum_eq_single i ?_ ?_
    · intro α _ hα
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [interiorMetricInv_eq_zero Rc Ra t r θ φ (Ne.symm hα)]
      ring
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem]
  rw [show (∑ β : Fin 4, interiorMetricInv Rc Ra t r θ φ i i
        * interiorMetricInv Rc Ra t r θ φ i β * einstein Rc Ra t r θ φ i β)
      = interiorMetricInv Rc Ra t r θ φ i i * interiorMetricInv Rc Ra t r θ φ i i
          * einstein Rc Ra t r θ φ i i from by
    refine Finset.sum_eq_single i ?_ ?_
    · intro β _ hβ
      rw [interiorMetricInv_eq_zero Rc Ra t r θ φ (Ne.symm hβ), mul_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem]

/-- Off the diagonal the raised Einstein tensor vanishes, as it must: the metric
and the Einstein tensor are both diagonal. -/
lemma einsteinUp_eq_zero (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    einsteinUp Rc Ra t r θ φ i j = 0 := by
  rw [einsteinUp]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
  by_cases hα : α = i
  · by_cases hβ : β = j
    · subst hα
      subst hβ
      rw [einstein_eq_zero Rc Ra t r θ φ hRc hr h hA hsin hij, mul_zero]
    · rw [interiorMetricInv_eq_zero Rc Ra t r θ φ (Ne.symm hβ), mul_zero, zero_mul]
  · rw [interiorMetricInv_eq_zero Rc Ra t r θ φ (Ne.symm hα)]
    ring

/-- `G^{tt} = 3/(A² R_c²)`: the raised time-time component of the field
equations. -/
lemma einsteinUp_tt (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    einsteinUp Rc Ra t r θ φ 0 0
      = 8 * Real.pi * stressEnergyUp Rc Ra t r θ φ 0 0 := by
  rw [einsteinUp_diag, interiorMetricInv_tt,
    einstein_tt Rc Ra t r θ φ hRc hr h hA hsin,
    stressEnergyUp_tt Rc Ra t r θ φ hA, interiorDensity]
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin]

/-- `G^{rr} = 8πp a`: the raised radial component of the field equations. -/
lemma einsteinUp_rr (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    einsteinUp Rc Ra t r θ φ 1 1
      = 8 * Real.pi * stressEnergyUp Rc Ra t r θ φ 1 1 := by
  rw [einsteinUp_diag, interiorMetricInv_rr,
    einstein_rr Rc Ra t r θ φ hRc hr h hA hsin,
    stressEnergyUp_rr, interiorPressure]
  simp only [lapseSq]
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin]

/-- `G^{θθ} = 8πp/r²`: the raised angular component of the field equations. -/
lemma einsteinUp_thth (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    einsteinUp Rc Ra t r θ φ 2 2
      = 8 * Real.pi * stressEnergyUp Rc Ra t r θ φ 2 2 := by
  rw [einsteinUp_diag, interiorMetricInv_thth,
    einstein_thth Rc Ra t r θ φ hRc hr h hA hsin,
    stressEnergyUp_thth, interiorPressure]
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin]

/-- `G^{φφ} = 8πp/(r² sin²θ)`: the second raised angular component. -/
lemma einsteinUp_phph (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    einsteinUp Rc Ra t r θ φ 3 3
      = 8 * Real.pi * stressEnergyUp Rc Ra t r θ φ 3 3 := by
  rw [einsteinUp_diag, interiorMetricInv_phph,
    einstein_phph Rc Ra t r θ φ hRc hr h hA hsin,
    stressEnergyUp_phph, interiorPressure]
  field_simp [Real.pi_ne_zero, hRc, hr, hA, hsin]

/-- The field equations with both indices raised: `G^{ij} = 8π T^{ij}`, at all
sixteen index pairs. -/
lemma einsteinUp_eq (Rc Ra t r θ φ : ℝ) (hRc : Rc ≠ 0) (hr : r ≠ 0)
    (h : 0 < lapseSq Rc r) (hA : lapseCoeff Rc Ra r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (i j : Fin 4) :
    einsteinUp Rc Ra t r θ φ i j
      = 8 * Real.pi * stressEnergyUp Rc Ra t r θ φ i j := by
  fin_cases i <;> fin_cases j
  · exact einsteinUp_tt Rc Ra t r θ φ hRc hr h hA hsin
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · exact einsteinUp_rr Rc Ra t r θ φ hRc hr h hA hsin
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · exact einsteinUp_thth Rc Ra t r θ φ hRc hr h hA hsin
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · rw [einsteinUp_eq_zero Rc Ra t r θ φ hRc hr h hA hsin (by decide),
      stressEnergyUp_eq_zero Rc Ra t r θ φ (by decide), mul_zero]
  · exact einsteinUp_phph Rc Ra t r θ φ hRc hr h hA hsin

/-! ## H. The contracted Bianchi identity -/

/-- The raised Einstein tensor as a field on the coordinate chart. -/
noncomputable def einsteinUpChart (Rc Ra : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  einsteinUp Rc Ra (x 0) (x 1) (x 2) (x 3) i j

/-- Near a regular point the raised Einstein tensor is `8π` times the raised
stress-energy tensor. This is the pointwise field equation read as an identity of
fields, which is what the divergence needs. -/
lemma einsteinUpChart_eventuallyEq (Rc Ra : ℝ) (x : Fin 4 → ℝ)
    (hRc : Rc ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (h : 0 < lapseSq Rc (x 1))
    (hA : lapseCoeff Rc Ra (x 1) ≠ 0) (i j : Fin 4) :
    (fun y : Fin 4 → ℝ => einsteinUpChart Rc Ra y i j)
      =ᶠ[nhds x] fun y => 8 * Real.pi * stressEnergyUpChart Rc Ra y i j := by
  have hy1 : ∀ᶠ y : Fin 4 → ℝ in nhds x, y 1 ≠ 0 :=
    (isOpen_ne.preimage (continuous_apply 1)).mem_nhds hr
  have hysin : ∀ᶠ y : Fin 4 → ℝ in nhds x, Real.sin (y 2) ≠ 0 :=
    (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 2))).mem_nhds hsin
  have hAcont : Continuous fun s : ℝ => lapseCoeff Rc Ra s := by
    unfold lapseCoeff
    fun_prop
  have hyA : ∀ᶠ y : Fin 4 → ℝ in nhds x,
      lapseCoeff Rc Ra (y 1) ≠ 0 :=
    (isOpen_ne.preimage (hAcont.comp (continuous_apply 1))).mem_nhds hA
  have hlapseCont : Continuous fun s : ℝ => lapseSq Rc s := by
    unfold lapseSq
    fun_prop
  have hypos : ∀ᶠ y : Fin 4 → ℝ in nhds x, 0 < lapseSq Rc (y 1) :=
    (isOpen_lt continuous_const (hlapseCont.comp (continuous_apply 1))).mem_nhds h
  filter_upwards [hy1, hysin, hyA, hypos] with y h1 h2 h3 h4
  simp only [einsteinUpChart]
  exact einsteinUp_eq Rc Ra (y 0) (y 1) (y 2) (y 3) hRc h1 h4 h3 h2 i j

/-- The contracted Bianchi identity for the interior, `∇_μ G^{μν} = 0`. The
Einstein tensor equals `8π` times the stress-energy tensor near the point, and
that divergence vanishes, so this one does too. -/
lemma bianchi (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4)
    (hRc : Rc ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (h : 0 < lapseSq Rc (x 1))
    (hA : lapseCoeff Rc Ra (x 1) ≠ 0) :
    chartDivergence (fun i j k => christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) i j k)
      (fun y i j => einsteinUpChart Rc Ra y i j) x ν = 0 := by
  have hx : ∀ i j, einsteinUpChart Rc Ra x i j
      = 8 * Real.pi * stressEnergyUpChart Rc Ra x i j := fun i j =>
    einsteinUp_eq Rc Ra (x 0) (x 1) (x 2) (x 3) hRc hr h hA hsin i j
  have hd : ∀ μ : Fin 4, coordDeriv μ
      (fun y => einsteinUpChart Rc Ra y μ ν) x
      = 8 * Real.pi * coordDeriv μ
        (fun y => stressEnergyUpChart Rc Ra y μ ν) x := by
    intro μ
    rw [coordDeriv_congr_nhds μ x
      (einsteinUpChart_eventuallyEq Rc Ra x hRc hr hsin h hA μ ν),
      coordDeriv_const_mul]
  have h1 : (∑ μ : Fin 4, coordDeriv μ
        (fun y => einsteinUpChart Rc Ra y μ ν) x)
      = 8 * Real.pi * ∑ μ : Fin 4, coordDeriv μ
        (fun y => stressEnergyUpChart Rc Ra y μ ν) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => hd μ
  have h2 : (∑ μ : Fin 4, ∑ k : Fin 4,
        christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ k
          * einsteinUpChart Rc Ra x k ν)
      = 8 * Real.pi * ∑ μ : Fin 4, ∑ k : Fin 4,
        christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) μ μ k
          * stressEnergyUpChart Rc Ra x k ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx k ν]
    ring
  have h3 : (∑ μ : Fin 4, ∑ k : Fin 4,
        christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ k
          * einsteinUpChart Rc Ra x μ k)
      = 8 * Real.pi * ∑ μ : Fin 4, ∑ k : Fin 4,
        christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) ν μ k
          * stressEnergyUpChart Rc Ra x μ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx μ k]
    ring
  have hgoal : chartDivergence
      (fun i j k => christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) i j k)
      (fun y i j => einsteinUpChart Rc Ra y i j) x ν
      = 8 * Real.pi * stressEnergyDivergence Rc Ra x ν := by
    rw [chartDivergence, h1, h2, h3, stressEnergyDivergence, chartDivergence]
    ring
  rw [hgoal, stressEnergyDivergence_eq_zero Rc Ra x ν hRc hr hsin h hA, mul_zero]

end
