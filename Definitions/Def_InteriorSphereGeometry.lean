import Mathlib

/-!
# Geometry and fluid data for the interior of a constant-density sphere

This file collects the data of Schwarzschild's incompressible interior in areal
coordinates `(t, r, θ, φ)`: the metric and its inverse, the connection and its
coordinate derivatives, the Ricci and Einstein tensors, and the density,
pressure, four-velocity and stress-energy tensor of the fluid at rest in these
coordinates.

## Notation

`Rc` is the curvature radius of the interior three-sphere, `Rc ^ 2 = 3 / (8 π ρ)`,
and `Ra` is the areal radius of the fluid surface, with `sin χ_a = Ra / Rc`. The
four coordinates are `(t, r, θ, φ)` with `Fin 4` indices `0, 1, 2, 3`.

All index conventions are those of the accompanying theorem file: `Fin 4` numbers
`(t, r, θ, φ)`, index `0` is time, and the metric, Ricci and Einstein tensors are
lowered, their raised counterparts being obtained with `interiorMetricInv`.
-/

noncomputable section

namespace InteriorSphereGeometry

/-- The factor `1 - r²/Rc²` appearing in the radial component of the metric and in
the lapse coefficient. -/
def lapseSq (Rc r : ℝ) : ℝ := 1 - r ^ 2 / Rc ^ 2

/-- The lapse coefficient of the interior, `A = 3/2 cos χ_a - 1/2 √(1 - r²/Rc²)`,
with `cos χ_a = √(1 - Ra²/Rc²)`. At `r = Ra` it equals
`√(1 - Ra²/Rc²)`, which is also the value of the exterior coefficient there. -/
def lapseCoeff (Rc Ra r : ℝ) : ℝ :=
  3 / 2 * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2) - 1 / 2 * Real.sqrt (lapseSq Rc r)

/-- The derivative `A'` of the lapse coefficient in `r`. -/
def lapseCoeffPrime (Rc r : ℝ) : ℝ := r / (2 * Rc ^ 2 * Real.sqrt (lapseSq Rc r))

/-- The second derivative `A''` of the lapse coefficient in `r`. -/
def lapseCoeffSecond (Rc r : ℝ) : ℝ :=
  (1 / (2 * Rc ^ 2)) * (1 / Real.sqrt (lapseSq Rc r)
    + r ^ 2 / (Rc ^ 2 * lapseSq Rc r * Real.sqrt (lapseSq Rc r)))

/-- The interior metric in areal coordinates,
`ds² = -A² dt² + dr²/(1 - r²/Rc²) + r² (dθ² + sin²θ dφ²)`, as the matrix of its
components at `(t, r, θ, φ)`. -/
def interiorMetric (Rc Ra _t r θ _φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-(lapseCoeff Rc Ra r ^ 2), 0, 0, 0],
    ![0, (1 - r ^ 2 / Rc ^ 2)⁻¹, 0, 0],
    ![0, 0, r ^ 2, 0],
    ![0, 0, 0, r ^ 2 * Real.sin θ ^ 2]]

/-- The inverse of `interiorMetric`, with components
`g^{tt} = -1/A²`, `g^{rr} = 1 - r²/Rc²`, `g^{θθ} = 1/r²`, `g^{φφ} = 1/(r² sin²θ)`. -/
def interiorMetricInv (Rc Ra _t r θ _φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-(lapseCoeff Rc Ra r ^ 2)⁻¹, 0, 0, 0],
    ![0, 1 - r ^ 2 / Rc ^ 2, 0, 0],
    ![0, 0, (r ^ 2)⁻¹, 0],
    ![0, 0, 0, (r ^ 2 * Real.sin θ ^ 2)⁻¹]]

/-- The derivative of the component `g_{ij}` in the direction of the coordinate
numbered `n`, at `(t, r, θ, φ)`; the metric does not depend on `t` or `φ`. -/
def metricDeriv (Rc Ra t r θ φ : ℝ) (n i j : Fin 4) : ℝ :=
  if n = 1 then deriv (fun s : ℝ => interiorMetric Rc Ra t s θ φ i j) r
  else if n = 2 then deriv (fun s : ℝ => interiorMetric Rc Ra t r s φ i j) θ
  else 0

/-- The Christoffel symbol `Γⁱⱼₖ` of the interior metric, built from the inverse
metric and the coordinate derivatives of the metric. -/
def christoffel (Rc Ra t r θ φ : ℝ) (i j k : Fin 4) : ℝ :=
  1 / 2 * ∑ m : Fin 4, interiorMetricInv Rc Ra t r θ φ i m *
    (metricDeriv Rc Ra t r θ φ j m k + metricDeriv Rc Ra t r θ φ k m j -
      metricDeriv Rc Ra t r θ φ m j k)

/-- The derivative of a Christoffel symbol in the direction of the coordinate
numbered `n`. -/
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

/-- The Ricci scalar, the Ricci tensor contracted with the inverse metric. -/
def ricciScalar (Rc Ra t r θ φ : ℝ) : ℝ :=
  -ricci Rc Ra t r θ φ 0 0 / lapseCoeff Rc Ra r ^ 2
    + lapseSq Rc r * ricci Rc Ra t r θ φ 1 1
    + ricci Rc Ra t r θ φ 2 2 / r ^ 2
    + ricci Rc Ra t r θ φ 3 3 / (r ^ 2 * Real.sin θ ^ 2)

/-- The Einstein tensor `G_{μν} = R_{μν} - ½ R g_{μν}` of the interior. -/
def einstein (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  ricci Rc Ra t r θ φ i j
    - 1 / 2 * interiorMetric Rc Ra t r θ φ i j * ricciScalar Rc Ra t r θ φ

/-- The density of the incompressible interior, `ρ = 3/(8πRc²)`. -/
def interiorDensity (Rc : ℝ) : ℝ := 3 / (8 * Real.pi * Rc ^ 2)

/-- The pressure `p = (√a/A - 1)/(8πRc²)`, with `a = 1 - r²/Rc²`; it vanishes at
`r = Ra`, where `A = √a`. -/
def interiorPressure (Rc Ra r : ℝ) : ℝ :=
  (Real.sqrt (lapseSq Rc r) / lapseCoeff Rc Ra r - 1) / (8 * Real.pi * Rc ^ 2)

/-- The four-velocity of the fluid at rest in the areal coordinates, `u_t = -A`
and the other components zero. -/
def interiorFourVelocity (Rc Ra r : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then -lapseCoeff Rc Ra r else 0

/-- The stress-energy tensor `T_{ij} = (ρ + p) u_i u_j + p g_{ij}` of the fluid at
rest in the areal coordinates. -/
def interiorStressEnergy (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  (interiorDensity Rc + interiorPressure Rc Ra r)
      * interiorFourVelocity Rc Ra r i * interiorFourVelocity Rc Ra r j
    + interiorPressure Rc Ra r * interiorMetric Rc Ra t r θ φ i j

/-- The four-velocity of the fluid with an upper index, `u^t = 1/A`. -/
def velocityUp (Rc Ra r : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then (lapseCoeff Rc Ra r)⁻¹ else 0

/-- The stress-energy tensor with upper indices,
`T^{ij} = (ρ + p) u^i u^j + p g^{ij}`. -/
def stressEnergyUp (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  (interiorDensity Rc + interiorPressure Rc Ra r)
      * velocityUp Rc Ra r i * velocityUp Rc Ra r j
    + interiorPressure Rc Ra r * interiorMetricInv Rc Ra t r θ φ i j

/-- The derivative of a field on the chart in the direction of the coordinate
`μ`, taken along the coordinate line through `x`. -/
def coordDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x μ s)) (x μ)

/-- The raised stress-energy tensor as a field on the coordinate chart. -/
def stressEnergyUpChart (Rc Ra : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  stressEnergyUp Rc Ra (x 0) (x 1) (x 2) (x 3) i j

/-- The coordinate divergence `∇_μ T^{μν}` of a tensor field with a given
connection, `∂_μ T^{μν} + Γ^μ_{μλ} T^{λν} + Γ^ν_{μλ} T^{μλ}`, with partial
derivatives taken with `coordDeriv`. -/
def chartDivergence (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  (∑ μ : Fin 4, coordDeriv μ (fun y => T y μ ν) x)
    + (∑ μ : Fin 4, ∑ k : Fin 4, Γ μ μ k * T x k ν)
    + (∑ μ : Fin 4, ∑ k : Fin 4, Γ ν μ k * T x μ k)

/-- The coordinate divergence of the raised stress-energy tensor. -/
def stressEnergyDivergence (Rc Ra : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  chartDivergence (fun i j k => christoffel Rc Ra (x 0) (x 1) (x 2) (x 3) i j k)
    (fun y i j => stressEnergyUpChart Rc Ra y i j) x ν

/-- The Einstein tensor of the interior with both indices raised,
`G^{ij} = g^{iα} g^{jβ} G_{αβ}`. -/
def einsteinUp (Rc Ra t r θ φ : ℝ) (i j : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4,
    interiorMetricInv Rc Ra t r θ φ i α * interiorMetricInv Rc Ra t r θ φ j β
      * einstein Rc Ra t r θ φ α β

/-- The raised Einstein tensor as a field on the coordinate chart. -/
def einsteinUpChart (Rc Ra : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  einsteinUp Rc Ra (x 0) (x 1) (x 2) (x 3) i j

end InteriorSphereGeometry
