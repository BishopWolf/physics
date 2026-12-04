# Vulkan tensor pass

GPU evaluation of the curvature tensors for a metric supplied analytically as a
function of the coordinates, used as a numerical check on the Physlib theorems
this repository reports on.

## Pipeline

`shaders/tensor.comp` (GLSL 450, `local_size_x = 64`) is dispatched over a flat
lattice of spacetime points. Per point it evaluates:

```
g_ab  ->  ∂_μ g_ab (central differences)
      ->  Γ^k_ij = ½ g^{kl}(∂_i g_jl + ∂_j g_il − ∂_l g_ij)
      ->  ∂_μ Γ^k_ij (central differences)
      ->  R^ρ_σμν = ∂_μΓ^ρ_νσ − ∂_νΓ^ρ_μσ + Γ^ρ_μλΓ^λ_νσ − Γ^ρ_νλΓ^λ_μσ
      ->  Ric_σν = R^ρ_σρν,  R = g^{μν}Ric_μν,  G_μν = Ric_μν − ½ R g_μν
      ->  R_{ρσμν} = g_{ρλ}R^λ_σμν,  K = R_{ρσμν}R^{ρσμν}
      ->  E_ij = R_{t i t j} / √|g_tt g_ii g_tt g_jj|  (unit normal e_t)
      ->  C_abcd = R_abcd − ½ (η_ac Ric_bd − η_ad Ric_bc + η_bd Ric_ac − η_bc Ric_ad)
                     + (R/6)(η_ac η_bd − η_ad η_bc),  B_ij = ½ ε_ikl C_klj0
```

Output is 96 doubles per point: `g` (16), `Ric` (16), `R` (1), `G` (16),
Kretschmann `K` (1), the electric part `E_ij = C_0i0j` (16) and the magnetic
part `B_ij = ½ ε_ikl C_klj0` (16) of the Weyl tensor in the orthonormal frame,
`R^t_rtr`, `R^t_θtθ`, `R^r_θrθ`, `R^θ_φθφ`, the extrinsic curvature of the
time slice `K_ij = −½ ∂_t g_ij` (9, unit lapse, zero shift), and the defect of
the frame from orthonormality (1), all row-major. A diagonal metric uses the
normalised coordinate frame; Kerr uses the standard frame
`e_0 = ((r²+a²)∂_t + a∂_φ)/√(ΣΔ)`, `e_1 = √(Δ/Σ)∂_r`, `e_2 = ∂_θ/√Σ`,
`e_3 = −(a sin²θ ∂_t + ∂_φ)/√(Σ sin²θ)`, because its coordinate basis is not
orthogonal. The inverse metric
comes from a cofactor inverse of the 4×4 metric, so non-diagonal metrics are
handled; Kerr is the first case that exercises this.

The metric is selected by a push constant (`metricId`), with parameters `massM`,
`lambdaC`, and the lattice geometry `lo`, `stepv`, `grid`:

| id | metric | parameter |
| --- | --- | --- |
| 0 | Minkowski, `diag(−1, 1, 1, 1)` | — |
| 1 | Schwarzschild, `(−f, 1/f, r², r²sin²θ)`, `f = 1 − 2M/r` | `M` |
| 2 | Schwarzschild–de Sitter, `f = 1 − 2M/r − Λr²/3` | `M`, `Λ` |
| 3 | Kerr, Boyer–Lindquist, `g_tt`, `g_tφ`, `g_rr`, `g_θθ`, `g_φφ` | `M`, spin `a` |
| 4 | Reissner–Nordström, `f = 1 − 2M/r + Q²/r²` | `M`, charge `Q` |
| 5 | FLRW, `a(t) = 1 + Ht + t²`, curvature `k` | `H`, `k` |
| 6 | Interior Schwarzschild, `A = 3/2 cos χ_a − 1/2 √(1 − r²/Rc²)` | `Rc`, `Ra` |
| 7 | Flat FLRW in Cartesian comoving coordinates, `(−1, a², a², a²)` | `H` |
| 9 | Anisotropic Bianchi I (Kasner), `diag(−1, a₁², a₂², a₃²)` with `a_i = (1+t)^{p_i}` | — |
| 10 | Conformally flat planar slice (static), `diag(−1, s⁴, s⁴, s⁴)` with `s = 1 + r` | — |
| 8 | Vacuum Milne slicing, `(−1, a²/(1+r²), a²r², a²r²sin²θ)`, `a = 1 + t`, `k = −1` | — |

## Host

`src/gr_vulkan.c` creates a compute-only device (prefers a discrete GPU), a
host-visible SSBO of 95 doubles per point, runs the fourteen cases, and checks the
closed forms proved in Physlib, exiting nonzero on failure.

For the FLRW cases it also reads off `K_ij = -½ ∂_t g_ij` from the emitted
metric and checks it against `-(a'/a)h_ij`, together with `trK = -3a'/a`, the
kinetic combination `6(a'/a)²` and, on the curved slicing, the Hamiltonian
relation `2G_tt = ³R + (trK)² - K·K` with `³R = 6k/a²`. The momentum constraint
vanishes identically for these data (`K^i_j` is a spatially constant multiple
of the identity), so it is noted rather than measured.

For the synchronous slices — cases 5 (both curvatures), 7, 8, 9 and 10 — the
pass also checks the Gauss–Codazzi decomposition proved in
`Gravitation.AdaptedSlicing`. The host keeps an analytic copy of those metrics
(`metric_host`), differentiates that copy with the shader's `1e-4` central
differences and rebuilds the connection, the four-dimensional Riemann tensor and
the extrinsic curvature from it, so the check does not inherit the lattice step
of the emitted fields. It verifies the Gauss relation
`⁴R^a_bcd = ³R^a_bcd + K^a_c K_bd − K^a_d K_bc`, the Codazzi–Mainardi relation
`⁴R^t_ijk = −(∇_jK_ik − ∇_kK_ij)`, and the spatial, mixed and time–time
components `⁴R_ij = ³R_ij − ∂_tK_ij + (trK)K_ij − 2K_im K^m_j`,
`⁴R_ti = ∂_i(trK) − D_jK^j_i`, `⁴R_tt = ∂_t(trK) − K^a_b K^b_a`, and the scalar
identity `⁴R = ³R + (trK)² − K_ab K^ba − ∂_t(trK) − h^{ij}∂_tK_ij`, with the two
derivatives of the trace taken termwise. The last four compare against the
*emitted* Ricci tensor, so they test the shader against the decomposition and not
the decomposition with itself. The first two are identities of one and the same
connection, so they hold at roundoff (`≤ 3e-16`); the other four are `≤ 6.9e-8` on
all five metrics. Residuals are relative to the sum of the magnitudes of the terms
in the identity, and the tolerance is `1e-5`. The identity is stated for an
adapted slicing (`g_tt = −1`, `g_ti = 0`), so it does not apply to Kerr or
Reissner–Nordström, whose metrics are not in that form (`g_tφ ≠ 0` for Kerr);
their scalar curvature is gated through `max|Ric|` and `max|R|` instead.

For cases 0–2 it checks `max|Ric|` (cases 0, 1) or `max|Ric − Λg|` (case 2) and
the frame Ricci tensor against `Λ diag(−1,1,1,1)`
(`SchwarzschildDeSitterSpacetime.frameRicciTensor_eq`). For case 4 the same
frame statement is checked against `diag(Q²/r⁴, −Q²/r⁴, Q²/r⁴, Q²/r⁴)`, the
Maxwell stress tensor of the charge; on every metric but Kerr the magnetic part
`B_ab` is checked to vanish, which is what static and spherically symmetric (or
conformally flat) data require. For case 3 the emitted frame is checked to be
orthonormal, the magnetic part to be nonzero (the rotation has a gravitomagnetic
Weyl part), the type-D identity `E·E − B·B = C_abcd C^abcd / 8`, which ties
the frame Weyl tensor to the coordinate Kretschmann scalar, and both Weyl parts
against the closed form of the Weyl scalar, `Ψ₂ = −M/(r − i a cos θ)³`, which
gives `E = diag(0, 2Re Ψ₂, −Re Ψ₂, −Re Ψ₂)` and
`B = diag(0, −2Im Ψ₂, Im Ψ₂, Im Ψ₂)`. For cases 1 and 2 it also
checks the Kretschmann scalar against `48M²/r⁶` (`kretschmann_scalar`) — and,
for case 2, the lifted invariant `48M²/r⁶ + 8Λ²/3` (`kretschmann_sds`) — the Weyl
electric part against `diag(0, −2k, k, k)` with `k = M/r³` after adding back the
trace `Λ/3`, and the four Riemann components
`R^t_rtr = (2M/r³ + Λ/3)/f`, `R^t_θtθ = R^r_θrθ = Λr²/3 − M/r`,
`R^θ_φφ = (2M/r + Λr²/3) sin²θ`.

Case 3 checks the Kerr vacuum: `Ric = 0` and `G = 0` from the Boyer–Lindquist
metric, which is `KerrSpacetime.ricciTensor_eq_zero` and `KerrSpacetime.einsteinTensor_eq_zero`. It also
checks the Kerr Kretschmann scalar
`K = 48M²(r⁶ − 15a²r⁴cos²θ + 15a⁴r²cos⁴θ − a⁶cos⁶θ)/Σ⁶`, `Σ = r² + a²cos²θ`,
which contracts the full Riemann tensor of a non-diagonal metric rather than
its trace. It also checks the contracted Bianchi identity `∇_a G^{ab} = 0` by
second-order lattice differences of the emitted `G`, with the connection
recovered from differences of the emitted metric; for a vacuum metric the
residual is a consistency check on the emitted tensor field.

Case 4 checks the Reissner–Nordström Einstein–Maxwell equations
`G_ij = 8π T_ij` of `ReissnerNordstromSpacetime.einsteinTensor_eq_maxwell`, with the Maxwell stress-energy
of `F_01 = −Q/r²`. The expected right-hand side is
`diag(Q²f/r⁴, −Q²/(f r⁴), Q²/r², Q²sin²θ/r²)`. Besides `G = 8πT` it checks
the scalar curvature `R = 0` (the Maxwell stress-energy is traceless) and the
Kretschmann scalar `K = 48M²/r⁶ − 96MQ²/r⁷ + 56Q⁴/r⁸`, which involves the
angular components of the Riemann tensor. Since `G` is nonzero here, the
contracted Bianchi identity `∇_a G^{ab} = 0` is a genuine conservation test:
the lattice residual is `6.83e-5` against a curvature scale of `0.028`.

Case 5 checks the FLRW closed forms `FLRWSpacetime.ricciTensor`, `FLRWSpacetime.ricciScalar` and
`FLRWSpacetime.einsteinTensor` for `a(t) = 1 + Ht + t²` (so `a'' = 2` is exercised) and
spatial curvature `k`.

Case 6 checks the interior Schwarzschild metric of the incompressible sphere:
`G` against `8π diag(ρ, p, p, p)`, with constant density `ρ = 3/(8πRc²)` and the
pressure `p = ρ(2cos χ_a/(3cos χ_a − cos χ) − 1)`. The Lean module proves the
junction conditions and the Buchdahl bound, not the interior field equations;
this case is the textbook solution, checked numerically.

Cases 1 and 2 appear twice, at a second mass (`M = 2`, radial range starting at
`r = 5`) and with negative cosmological constant (`Λ = −0.05`), so the
closed-form checks are not tuned to one parameter set and cover both signs of
the de Sitter term.

Schwarzschild is the `Λ = 0` special case of the same expressions; `sin²θ` is
taken from the emitted `g_φφ/g_θθ`, which is exact. No validation layers, no
staging buffers, no external dependencies beyond `libvulkan`.

## Accuracy

Double precision (`GL_ARB_gpu_shader_fp64`) with `h = 1e-4`. The host queries
`shaderFloat64` and refuses a device without it. The central differences are
second-order accurate, so truncation is about `h² = 1e-8` and roundoff about
`ε/h² ≈ 1e-8`.

Measured on an AMD RX 570 (RADV POLARIS10, Vulkan 1.4.363) and on lavapipe
(llvmpipe, LLVM 23.1.5, Vulkan 1.4.363 — the driver CI runs), 108 lattice points:

| Case | check | RX 570 | lavapipe |
| --- | --- | --- | --- |
| Schwarzschild | `max\\|Ric\\|` | `1.83e-7` | `1.80e-7` |
| Schwarzschild | Kretschmann vs `48M²/r⁶` | `1.11e-7 rel` | `1.06e-7 rel` |
| Schwarzschild–de Sitter | `max\\|Ric − Λg\\|` | `6.94e-7` | `6.62e-7` |
| Schwarzschild–de Sitter | `K` vs `48M²/r⁶ + 8Λ²/3` | `1.91e-7 rel` | `1.79e-7 rel` |
| Kerr `a = 0.5` | `max\\|Ric\\|`, `max\\|G\\|` | `2.10e-7, 1.42e-7` | `1.78e-7, 1.28e-7` |
| Kerr `a = 0.5` | `K` vs the closed form | `1.71e-7 rel` | `1.85e-7 rel` |
| Kerr `a = 0.5` | `max\\|∇_a G^{ab}\\|` (contracted Bianchi) | `5.04e-9` | `4.84e-9` |
| Reissner–Nordström `Q = 0.5` | `max\\|G − 8πT\\|`, `max\\|R\\|` | `1.08e-7, 2.41e-8` | `1.16e-7, 2.23e-8` |
| Reissner–Nordström `Q = 0.5` | `K` vs the closed form | `1.17e-7 rel` | `1.12e-7 rel` |
| Reissner–Nordström `Q = 0.5` | `max\\|∇_a G^{ab}\\|` (`G ≠ 0`) | `6.83e-5` | `6.83e-5` |
| FLRW `H = 1`, `k = 0.3` | `Ric`, `R`, `G` vs closed forms | `1.27e-6` | `1.24e-6` |
| Interior Schwarzschild `Rc = 5`, `Ra = 4` | `max\\|G − 8π diag(ρ,p,p,p)\\|` | `8.89e-8` | `9.17e-8` |
| FLRW flat Cartesian `a = 1 + Ht + t²` | `\\|K_ij + aa'δ_ij\\|`, `\\|trK + 3a'/a\\|`, `\\|(trK)² − K·K − 6(a'/a)²\\|` | `1.26e-7` | `1.26e-7` |
| Milne `a = 1 + t`, `k = −1` | `max\\|Ric\\|`, `max\\|G\\|` (vacuum) and the ADM checks above | `1.03e-6` | `9.99e-7` |
| Kasner, `p = (−1/3, 2/3, 2/3)` | `max\\|Ric\\|`, `max\\|G\\|` (vacuum), `\\|K_ij + (p_i/(1+t))h_ij\\|`, `\\|trK + 1/(1+t)\\|`, `\\|K·K − 1/(1+t)²\\|` | `2.48e-8` | `1.66e-8` |
| Kasner flow | `\\|∂_t h_ij + 2K_ij\\|`, `\\|∂_t K^i_j − (trK)K^i_j\\|`, from a central difference of the closed-form scale factors against the computed extrinsic curvature | `2.22e-9` | `2.22e-9` |
| Planar slice, `s = 1 + r` | `\\|G_ij − diag(0, 4, −2, −2)/s²\\|`, `\\|2G_tt − ³R\\|` | `8.00e-8` | `8.00e-8` |
| FLRW `k = 0.3` | `\\|K_ij + (a'/a)h_ij\\|`, `\\|trK + 3a'/a\\|`, `\\|(trK)² − K·K − 6(a'/a)²\\|`, `\\|2G_tt − ³R − (trK)² + K·K\\|` | `9.73e-7` | `9.40e-7` |
| Schwarzschild `M = 2`, `r ∈ [5, 5.75]` | `max\\|Ric\\|`, `K` | `1.93e-7, 1.05e-7 rel` | `1.91e-7, 1.02e-7 rel` |
| Schwarzschild–de Sitter `Λ = −0.05` | `max\\|Ric − Λg\\|`, `K` | `1.83e-7, 7.51e-8 rel` | `1.80e-7, 8.56e-8 rel` |
| Synchronous slices (cases 5, 7, 8, 9, 10) | `\|Gauss\|`, `\|Codazzi\|` | `≤ 3e-16` | — |
| Synchronous slices (cases 5, 7, 8, 9, 10) | `\|R_ij\|`, `\|R_ti\|`, `\|R_tt\|`, `\|R\|` against the emitted Ricci | `6.8e-8, 1.5e-8, 1.1e-8, 2.3e-8` | — |


GLSL has no double-precision `sin`, so the metric's `sin²θ` is expanded in
double around the float `sin`/`cos` of each lattice line's base angle.
Evaluating `sin` in float directly would put a `1e-7` kink in `θ`, which the
difference quotient amplifies by `1/h`. Kerr and Reissner–Nordström use the
same expansion.

The tolerances reflect the discretisation, not the theorems: the Lean
statements are exact. The four static metric cases (Minkowski, Schwarzschild,
Schwarzschild–de Sitter, Reissner–Nordström) run at `1e-6`; the rest run at
`1e-5`, because the Boyer–Lindquist metric has larger coordinate derivatives
near `r = 3` than the static metrics, FLRW's deviation (`1.27e-6`) is
second-derivative noise from the `a''` term, and the anisotropic, Milne and
initial-data cases carry the same noise on their time dependence.

## Where each check is used

Every residual quoted in the accounts is produced by one of the checks
described in this file, and the table below says where each case is quoted. The
grouping is by case, because the accounts quote them that way.

| Case | Quoted in |
| --- | --- |
| Minkowski | account 1, Section 8, as the flat control, whose residuals vanish exactly |
| Schwarzschild | account 1, Section 8; the Kretschmann sum also in the Figure 2 caption of Section 5 |
| Schwarzschild–de Sitter, `Λ = 0.1` | account 1, Section 8, and the same caption |
| Kerr | account 1, Section 8 |
| Reissner–Nordström | account 1, Section 8 |
| FLRW `k = 0.3` and `k = 0` | account 1, Section 8 (field equations); account 2, Section 6 (initial data) |
| Interior Schwarzschild | account 1, Section 5, in the paragraph that disclaims a derivation, and Section 8; task T8 |
| FLRW flat Cartesian | account 2, Section 6 |
| FLRW `k = 0.3`, initial data | account 2, Section 6 |
| Milne | account 2, Section 5 in the prose, and Section 6 |
| Kasner and the Kasner flow | account 2, Section 5 in the prose, and Section 6 |
| Planar slice | account 2, Section 5 in the prose, and Section 6 |
| Schwarzschild `M = 2`; Schwarzschild–de Sitter `Λ = −0.05` | account 1, Section 8: the parameter repeats that keep a tolerance from being tuned to one parameter set |

CI runs the whole check on lavapipe, so it needs no GPU runner. It installs
`vulkan-tools` and prints `vulkaninfo --summary` rather than pinning
`VK_ICD_FILENAMES`: a wrong path makes the loader enumerate zero devices instead
of falling back to its default scan.

## Frame Ricci against `Λη`

For the diagonal cases 0–2 the host forms the orthonormal-frame components
`Ric_ab / sqrt(|g_aa g_bb|)` and checks them against `Λ diag(−1,1,1,1)`, the
frame statement proved as `frameRicciTensor_eq`; at `Λ = 0` this is the vanishing of the
Schwarzschild frame Ricci tensor (`SchwarzschildSpacetime.ricciTensor_eq_zero`). Reported as
`frame Ricci |Ric - Lambda eta|`.
