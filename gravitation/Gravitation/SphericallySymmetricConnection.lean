/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Gravitation.Relativity.Metrics.Christoffel
public import Gravitation.SobolevInitialData

/-!

# The connection of a static spherically symmetric metric

## i. Overview

A static spherically symmetric line element in areal coordinates `(t, r, θ, φ)`
has the form

`ds² = -f(r) dt² + dr²/h(r) + r² (dθ² + sin² θ dφ²)`,

with `f` and `h` arbitrary positive functions.  This file records that metric and
its inverse, proves the inverse relation away from the centre and the axis, and
evaluates the Christoffel symbols.

The derivative of a metric component in a coordinate direction is recorded as a
table `sphericalMetricDeriv`, built from the two values `f'` and `h'` of the
derivatives of `f` and `h`; `sphericalMetricDeriv_eq` identifies the table with
the actual coordinate derivative of the metric under `HasDerivAt` hypotheses, so
the nine nonvanishing symbols below are those of the metric itself.

Section D closes the loop: the table is identified with the Christoffel symbol
that the library's general coordinate operator produces from the metric and its
inverse, so the closed form is proved to be the connection of the metric rather
than only a table of the right shape.

Every solution treated in the library is an instance: the constant-density
interior of `Gravitation.InteriorSphereConnection` is the case `f = A²`,
`h = 1 - r²/Rc²`, and the exterior is `f = h = 1 - 2M/r`.

For the Schwarzschild-like case `h = f` the same table is already recorded, and
identified with the coordinate Christoffel symbols, in
`Gravitation.Relativity.Metrics.StaticSphericalMetric.Christoffel`. The interior
is the reason for the independent `h` here: its `g_tt` and `g_rr` are not
reciprocal, `g_tt = -A²` while `g_rr = 1/a`.

## ii. Key results

* `sphericalMetric`, `sphericalMetricInv` : the metric and its inverse.
* `sphericalMetric_mul_inv` : the inverse relation away from the singular locus.
* `sphericalMetricDeriv` : the table of coordinate derivatives of the metric.
* `sphericalMetricDeriv_eq` : the table is the coordinate derivative of the
  metric, given `HasDerivAt f f' r` and `HasDerivAt h h' r`.
* `sphericalChristoffel` : the Christoffel symbol `Γⁱⱼₖ`.
* `sphericalChristoffel_t_tr`, `_r_tt`, `_r_rr`, `_r_thth`, `_th_rth`,
  `_r_phph`, `_th_phph`, `_ph_rph`, `_ph_thph` : the nine nonvanishing symbols.
* `sphericalChristoffel_symm` : the interchange of the lower indices.
* `sphericalChristoffel_eq_zero` : every other symbol vanishes.
* `sphericalChristoffel_eq_christoffel` : the table is the Levi-Civita connection
  of the metric, as computed by the general coordinate operator.

## iii. Table of contents

- A. The metric and its inverse
- B. The derivative table
- C. The Christoffel symbols
  - C.1. The symbol as a function of the table
  - C.2. The nine nonvanishing values
  - C.3. The symmetry of the lower indices
  - C.4. The symbols that vanish
- D. Agreement with the general Christoffel operator

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6. [ref: wald_1984_general_relativity]

-/

@[expose] public section

namespace GeneralRelativity.InitialData

open Matrix

-- The nine values below are read off the same table, and each proof cites the
-- whole table so that the sums reduce uniformly; some entries are never reached.
set_option linter.unusedSimpArgs false

/-! ## A. The metric and its inverse -/

/-- The static spherically symmetric metric `-f(r) dt² + dr²/h(r) + r² dΩ²` at
the point `(t, r, θ, φ)`. -/
noncomputable def sphericalMetric (f h : ℝ → ℝ) (_t r θ _φ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(f r), 0, 0, 0;
     0, (h r)⁻¹, 0, 0;
     0, 0, r ^ 2, 0;
     0, 0, 0, r ^ 2 * Real.sin θ ^ 2]

/-- The inverse of `sphericalMetric`: reciprocal entries on the diagonal and zero
elsewhere. -/
noncomputable def sphericalMetricInv (f h : ℝ → ℝ) (_t r θ _φ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-(f r))⁻¹, 0, 0, 0;
     0, h r, 0, 0;
     0, 0, (r ^ 2)⁻¹, 0;
     0, 0, 0, (r ^ 2 * Real.sin θ ^ 2)⁻¹]

/-- Away from the centre, off the axis, and where `f` and `h` do not vanish, the
inverse metric multiplies the metric to the identity. -/
lemma sphericalMetric_mul_inv (f h : ℝ → ℝ) (t r θ φ : ℝ) (hf : f r ≠ 0) (hh : h r ≠ 0)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    sphericalMetric f h t r θ φ * sphericalMetricInv f h t r θ φ = 1 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h3 : r ^ 2 * Real.sin θ ^ 2 ≠ 0 := mul_ne_zero hr2 (pow_ne_zero 2 hsin)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphericalMetric, sphericalMetricInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hf, hh, hr2, h3]

/-! ## B. The derivative table -/

/-- The derivative of a metric component in the direction of the coordinate
numbered `n`, written in terms of the values `f'` and `h'` of the derivatives of
`f` and `h` at `r`. `sphericalMetricDeriv_eq` shows that this is the coordinate
derivative of `sphericalMetric`. -/
noncomputable def sphericalMetricDeriv (_f h : ℝ → ℝ) (f' h' r θ : ℝ) (n i j : Fin 4) : ℝ :=
  if n = 1 then
    (if i = 0 ∧ j = 0 then -f'
     else if i = 1 ∧ j = 1 then -h' / (h r) ^ 2
     else if i = 2 ∧ j = 2 then 2 * r
     else if i = 3 ∧ j = 3 then 2 * r * Real.sin θ ^ 2
     else 0)
  else if n = 2 then
    (if i = 3 ∧ j = 3 then 2 * r ^ 2 * Real.sin θ * Real.cos θ else 0)
  else 0

/-- The `r`-derivative of the metric is the table. -/
lemma sphericalMetricDeriv_r (f h : ℝ → ℝ) (f' h' r θ : ℝ)
    (hf : HasDerivAt f f' r) (hh : HasDerivAt h h' r) (hh0 : h r ≠ 0) (i j : Fin 4) :
    deriv (fun s : ℝ => sphericalMetric f h 0 s θ 0 i j) r
      = sphericalMetricDeriv f h f' h' r θ 1 i j := by
  have hinv : deriv (fun s : ℝ => (h s)⁻¹) r = -h' / h r ^ 2 := (hh.inv hh0).deriv
  fin_cases i <;> fin_cases j <;>
    simp [sphericalMetric, sphericalMetricDeriv, hf.deriv, hinv]

/-- The `θ`-derivative of the metric is the table. -/
lemma sphericalMetricDeriv_th (f h : ℝ → ℝ) (f' h' r θ : ℝ) (i j : Fin 4) :
    deriv (fun s : ℝ => sphericalMetric f h 0 r s 0 i j) θ
      = sphericalMetricDeriv f h f' h' r θ 2 i j := by
  fin_cases i <;> fin_cases j <;> simp [sphericalMetric, sphericalMetricDeriv]
  ring

/-- The table is the coordinate derivative of the metric in every direction:
the derivatives in `t` and `φ` vanish because the metric does not depend on
them. -/
lemma sphericalMetricDeriv_eq (f h : ℝ → ℝ) (f' h' r θ : ℝ)
    (hf : HasDerivAt f f' r) (hh : HasDerivAt h h' r) (hh0 : h r ≠ 0) (n i j : Fin 4) :
    (if n = 1 then deriv (fun s : ℝ => sphericalMetric f h 0 s θ 0 i j) r
     else if n = 2 then deriv (fun s : ℝ => sphericalMetric f h 0 r s 0 i j) θ
     else 0) = sphericalMetricDeriv f h f' h' r θ n i j := by
  fin_cases n
  · simp [sphericalMetricDeriv]
  · exact sphericalMetricDeriv_r f h f' h' r θ hf hh hh0 i j
  · exact sphericalMetricDeriv_th f h f' h' r θ i j
  · simp [sphericalMetricDeriv]

/-! ## C. The Christoffel symbols -/

/-! ### C.1. The symbol as a function of the table -/

/-- The Christoffel symbol `Γⁱⱼₖ` of the static spherically symmetric metric,
built from the inverse metric and the derivative table. By
`sphericalMetricDeriv_eq` this is the symbol of the metric itself. -/
noncomputable def sphericalChristoffel (f h : ℝ → ℝ) (f' h' r θ : ℝ) (i j k : Fin 4) : ℝ :=
  1 / 2 * ∑ m : Fin 4, sphericalMetricInv f h 0 r θ 0 i m *
    (sphericalMetricDeriv f h f' h' r θ j m k
      + sphericalMetricDeriv f h f' h' r θ k m j
      - sphericalMetricDeriv f h f' h' r θ m j k)

/-! ### C.2. The nine nonvanishing values -/

/-- `Γᵗₜᵣ = f'/(2f)`. -/
lemma sphericalChristoffel_t_tr (f h : ℝ → ℝ) (f' h' r θ : ℝ) (hf : f r ≠ 0) :
    sphericalChristoffel f h f' h' r θ 0 0 1 = f' / (2 * f r) := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv]
  field_simp

/-- `Γʳₜₜ = h f'/2`. -/
lemma sphericalChristoffel_r_tt (f h : ℝ → ℝ) (f' h' r θ : ℝ) :
    sphericalChristoffel f h f' h' r θ 1 0 0 = f' * h r / 2 := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv]
  field_simp

/-- `Γʳᵣᵣ = -h'/(2h)`. -/
lemma sphericalChristoffel_r_rr (f h : ℝ → ℝ) (f' h' r θ : ℝ) (hh : h r ≠ 0) :
    sphericalChristoffel f h f' h' r θ 1 1 1 = -h' / (2 * h r) := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv]
  field_simp

/-- `Γʳθθ = -r h`. -/
lemma sphericalChristoffel_r_thth (f h : ℝ → ℝ) (f' h' r θ : ℝ) :
    sphericalChristoffel f h f' h' r θ 1 2 2 = -r * h r := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv, Fin.sum_univ_four]
  ring

/-- `Γθᵣθ = 1/r`. -/
lemma sphericalChristoffel_th_rth (f h : ℝ → ℝ) (f' h' r θ : ℝ) (hr : r ≠ 0) :
    sphericalChristoffel f h f' h' r θ 2 1 2 = 1 / r := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv, Fin.sum_univ_four]
  field_simp

/-- `Γʳφφ = -r h sin²θ`. -/
lemma sphericalChristoffel_r_phph (f h : ℝ → ℝ) (f' h' r θ : ℝ) :
    sphericalChristoffel f h f' h' r θ 1 3 3 = -r * h r * Real.sin θ ^ 2 := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv, Fin.sum_univ_four]
  ring

/-- `Γθφφ = -sinθ cosθ`. -/
lemma sphericalChristoffel_th_phph (f h : ℝ → ℝ) (f' h' r θ : ℝ) (hr : r ≠ 0) :
    sphericalChristoffel f h f' h' r θ 2 3 3 = -Real.sin θ * Real.cos θ := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv, Fin.sum_univ_four]
  field_simp

/-- `Γφᵣφ = 1/r`. -/
lemma sphericalChristoffel_ph_rph (f h : ℝ → ℝ) (f' h' r θ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    sphericalChristoffel f h f' h' r θ 3 1 3 = 1 / r := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv, Fin.sum_univ_four]
  field_simp [hr, hsin]

/-- `Γφθφ = cot θ`. -/
lemma sphericalChristoffel_ph_thph (f h : ℝ → ℝ) (f' h' r θ : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    sphericalChristoffel f h f' h' r θ 3 2 3 = Real.cos θ / Real.sin θ := by
  simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv, Fin.sum_univ_four]
  field_simp [hr, hsin]

/-! ### C.3. The symmetry of the lower indices -/

/-- The derivative table is symmetric in the metric indices. -/
lemma sphericalMetricDeriv_symm (_f h : ℝ → ℝ) (f' h' r θ : ℝ) (n i j : Fin 4) :
    sphericalMetricDeriv f h f' h' r θ n i j = sphericalMetricDeriv f h f' h' r θ n j i := by
  fin_cases n <;> fin_cases i <;> fin_cases j <;> simp [sphericalMetricDeriv]

/-- The Christoffel symbols are symmetric in the lower indices. -/
lemma sphericalChristoffel_symm (f h : ℝ → ℝ) (f' h' r θ : ℝ) (i j k : Fin 4) :
    sphericalChristoffel f h f' h' r θ i j k
      = sphericalChristoffel f h f' h' r θ i k j := by
  simp only [sphericalChristoffel]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sphericalMetricDeriv_symm f h f' h' r θ m k j]
  ring

/-! ### C.4. The symbols that vanish -/

/-- Every symbol other than the nine listed above vanishes. -/
lemma sphericalChristoffel_eq_zero (f h : ℝ → ℝ) (f' h' r θ : ℝ) {i j k : Fin 4}
    (hnot : ¬ ((i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 0)
          ∨ (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1)
          ∨ (i = 1 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 2)
          ∨ (i = 1 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 3 ∧ k = 1)
          ∨ (i = 2 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 3 ∧ k = 2)
          ∨ (i = 3 ∧ j = 1 ∧ k = 3) ∨ (i = 3 ∧ j = 2 ∧ k = 3))) :
    sphericalChristoffel f h f' h' r θ i j k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv]

/-! ## D. Agreement with the general Christoffel operator -/

/-- The closed-form table is the Levi-Civita connection of the metric: it agrees
with the Christoffel symbol that the library's general coordinate operator builds
from `sphericalMetric` and `sphericalMetricInv`. -/
lemma sphericalChristoffel_eq_christoffel (f h : ℝ → ℝ) (f' h' : ℝ) (x : Fin 4 → ℝ)
    (hf : HasDerivAt f f' (x 1)) (hh : HasDerivAt h h' (x 1))
    (hh0 : h (x 1) ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (k i j : Fin 4) :
    GeneralRelativity.Metrics.christoffel
        (fun y => sphericalMetric f h (y 0) (y 1) (y 2) (y 3))
        (fun y => sphericalMetricInv f h (y 0) (y 1) (y 2) (y 3)) x k i j
      = sphericalChristoffel f h f' h' (x 1) (x 2) k i j := by
  have hdiag : ∀ l : Fin 4, l ≠ k →
      sphericalMetricInv f h (x 0) (x 1) (x 2) (x 3) k l = 0 := by
    intro l hl
    fin_cases k <;> fin_cases l <;> simp_all [sphericalMetricInv]
  have hderiv : deriv (fun s : ℝ => (h s)⁻¹) (x 1) = -h' / h (x 1) ^ 2 :=
    (hh.inv hh0).deriv
  rw [GeneralRelativity.Metrics.christoffel_diag _ _ x k i j hdiag]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [sphericalChristoffel, sphericalMetricDeriv, sphericalMetricInv, sphericalMetric,
      CoordinateCurvature.coordDeriv_eq_deriv_update, hf.deriv, hh.deriv,
      hderiv, one_div, Fin.sum_univ_four, pow_ne_zero 2 hh0] <;>
    field_simp [hh0, hr, hsin]
  all_goals simp

end GeneralRelativity.InitialData
