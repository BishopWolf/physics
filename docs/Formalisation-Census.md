# Formalisation census and source format

Engineering companion to the four accounts `docs/1-Einstein-Formalisation.md`,
`docs/2-Cauchy-Problem.md`, `docs/3-CBG-Theorem.md` and
`docs/4-Modified-Theories.md`. Those manuscripts are written for physicists and
avoid implementation detail; this page carries the per-module declaration
census, the tooling that checks it, and the source-format note. The physics
content is not duplicated here.

## Checks

```sh
cd gravitation
lake exe cache get          # Mathlib oleans
lake build                  # silent: zero messages
bash ../scripts/check_messages.sh
bash ../scripts/audit_axioms.sh
bash ../scripts/proof_status.sh --check
cd vulkan && make && ./gr_vulkan shaders/tensor.comp.spv
```

CI runs the silent-build check, the axiom audit and the proof-status check on
every push and pull request, and runs the Vulkan pass on the lavapipe software
driver, so no GPU runner is required.

## A. Declaration census

Generated from `gravitation/.lake/decls.tsv` by the axiom audit. The table covers
the local top-level modules and the 103 vendored modules under
`Gravitation.{Relativity,Cosmology,Mathematics,ClassicalMechanics}.*`, including
the branch's `Schwarzschild.IncompressibleSphere`; the local
`Gravitation.KretschmannTotal` addendum contributes two corollaries. The names
in the proofs are the `GeneralRelativity` ones either way.

| Module | Declarations |
| --- | --- |
| `Gravitation.AdaptedSlicing` | 92 |
| `Gravitation.InitialDataInterface` | 89 |
| `Gravitation.ManifoldInterface` | 83 |
| `Gravitation.WeakCosmicCensorship.PullbackCurvature` | 101 |
| `Gravitation.WeakCosmicCensorship.GaussQuadratic` | 8 |
| `Gravitation.InteriorSphereConnection` | 74 |
| `Gravitation.SobolevInitialData` | 72 |
| `Gravitation.GeneralSlicing` | 66 |
| `Gravitation.AqualVariation` | 63 |
| `Gravitation.Relativity.General.Schwarzschild.IncompressibleSphere` | 61 |
| `Gravitation.DiracCounting` | 53 |
| `Gravitation.WeakCosmicCensorship.CoordinateFramework` | 45 |
| `Gravitation.InteriorSphereCurvature` | 40 |
| `Gravitation.EddingtonFinkelstein` | 36 |
| `Gravitation.InteriorSphereConservation` | 34 |
| `Gravitation.SchwarzschildManifold` | 34 |
| `Gravitation.KruskalSzekeres` | 33 |
| `Gravitation.Perturbation` | 32 |
| `Gravitation.Relativity.General.ReissnerNordstrom.Basic` | 31 |
| `Gravitation.Relativity.General.SchwarzschildDeSitter.Basic` | 31 |
| `Gravitation.ReducedCauchy` | 29 |
| `Gravitation.CauchyInterfaces` | 27 |
| `Gravitation.Kasner` | 27 |
| `Gravitation.Bianchi` | 26 |
| `Gravitation.Relativity.General.SchwarzschildDeSitter.DeSitterFrame` | 26 |
| `Gravitation.PPNParameters` | 25 |
| `Gravitation.InteriorSphereFieldEquations` | 24 |
| `Gravitation.Relativity.General.Kerr.Basic` | 24 |
| `Gravitation.Relativity.General.Riemann.Basic` | 24 |
| `Gravitation.Relativity.General.Schwarzschild.Basic` | 24 |
| `Gravitation.Relativity.Modified.ChameleonScreening` | 24 |
| `Gravitation.WeakCosmicCensorship.InitialData` | 25 |
| `Gravitation.Mathematics.Calculus.CoordDeriv` | 22 |
| `Gravitation.Relativity.Modified.EinsteinAether` | 21 |
| `Gravitation.SphericallySymmetricConnection` | 21 |
| `Gravitation.WaveEnergy3D` | 21 |
| `Gravitation.ConformalDecomposition` | 20 |
| `Gravitation.Relativity.General.CoordinateMetric.Basic` | 20 |
| `Gravitation.Cosmology.FLRW.LinearGrowth` | 19 |
| `Gravitation.Relativity.Modified.KaluzaKlein.Basic` | 19 |
| `Gravitation.InhomogeneousSlices` | 18 |
| `Gravitation.Relativity.General.GravitationalConstant` | 18 |
| `Gravitation.Relativity.Modified.BransDicke` | 18 |
| `Gravitation.WaveEnergy` | 18 |
| `Gravitation.MogFieldTheory` | 17 |
| `Gravitation.Relativity.General.Schwarzschild.ElectricWeyl` | 17 |
| `Gravitation.GaugeRecovery` | 16 |
| `Gravitation.InteriorSphereMetric` | 15 |
| `Gravitation.Relativity.Modified.FRGravity` | 15 |
| `Gravitation.Relativity.Modified.TeVeS` | 15 |
| `Gravitation.Relativity.General.CoordinateMetric.CovariantRiemann` | 14 |
| `Gravitation.Relativity.General.GeodesicSystem` | 14 |
| `Gravitation.Relativity.Modified.MOG` | 14 |
| `Gravitation.Relativity.Modified.MOND` | 14 |
| `Gravitation.Relativity.Modified.Teleparallel.FLRWTorsion` | 14 |
| `Gravitation.WeakCosmicCensorship.Spacetime` | 14 |
| `Gravitation.ReducedWave3D` | 13 |
| `Gravitation.Relativity.General.CoordinateMetric.Christoffel` | 13 |
| `Gravitation.Relativity.General.CoordinateMetric.Riemann` | 13 |
| `Gravitation.WeakCosmicCensorship.MetricCompatibility` | 13 |
| `Gravitation.Cosmology.FLRW.Basic` | 12 |
| `Gravitation.Cosmology.FLRW.FriedmannEquations` | 12 |
| `Gravitation.MondFieldTheory` | 12 |
| `Gravitation.Relativity.General.Bianchi.Contracted` | 12 |
| `Gravitation.Relativity.General.SchwarzschildDeSitter.SchwarzschildDeSitterCurvature` | 12 |
| `Gravitation.Relativity.Metrics.Minkowski` | 12 |
| `Gravitation.Relativity.Metrics.StaticSphericalMetric.Basic` | 12 |
| `Gravitation.Relativity.Modified.EinsteinCartan.Contorsion` | 12 |
| `Gravitation.MaximalDevelopment` | 11 |
| `Gravitation.Relativity.General.Linearized.TraceReversed` | 11 |
| `Gravitation.Relativity.General.MinkowskiCoordinateMetric` | 11 |
| `Gravitation.Relativity.General.Riemann.OfConnection` | 11 |
| `Gravitation.Relativity.Metrics.StaticSphericalMetric.Christoffel` | 11 |
| `Gravitation.Relativity.Modified.MassiveGravity.DRGT` | 11 |
| `Gravitation.WaveCauchy` | 11 |
| `Gravitation.ClassicalMechanics.OrbitalMechanics.NewtonianGravity` | 10 |
| `Gravitation.Relativity.General.CoordinateMetric.ToRiemannTensor` | 10 |
| `Gravitation.Relativity.Modified.EinsteinCartan.Basic` | 10 |
| `Gravitation.Relativity.Modified.Nordstrom` | 10 |
| `Gravitation.Relativity.General.InitialData.Basic` | 9 |
| `Gravitation.Relativity.General.Kerr.KerrCurvature` | 9 |
| `Gravitation.Relativity.Metrics.MetricTrace` | 9 |
| `Gravitation.Relativity.Modified.EinsteinCartan.ModifiedTorsion` | 9 |
| `Gravitation.Relativity.Modified.MassiveGravity.FierzPauli` | 9 |
| `Gravitation.Relativity.Modified.Teleparallel.Basic` | 9 |
| `Gravitation.InteriorSphereEinstein` | 8 |
| `Gravitation.Relativity.Modified.Lovelock.Basic` | 8 |
| `Gravitation.Relativity.Modified.Lovelock.ConstantCurvature` | 8 |
| `Gravitation.Relativity.Tensors.Riemann.RiemannTensor` | 8 |
| `Gravitation.WeakCosmicCensorship.ChartCalculus` | 11 |
| `Gravitation.Cosmology.FLRW.ChristoffelForFriedmann` | 7 |
| `Gravitation.ExplicitDevelopments` | 7 |
| `Gravitation.InteriorSphereSpatial` | 7 |
| `Gravitation.Relativity.General.Kerr.ChristoffelForKerr` | 7 |
| `Gravitation.Relativity.Tensors.Einstein.EinsteinTensor` | 7 |
| `Gravitation.Relativity.Tensors.Einstein.EinsteinTensorConservation` | 7 |
| `Gravitation.WeakCosmicCensorship.AffineSlice` | 7 |
| `Gravitation.Relativity.General.Linearized.GaugeTransform` | 6 |
| `Gravitation.Relativity.General.Linearized.MinkowskiDalembertian` | 6 |
| `Gravitation.Relativity.Metrics.Basic` | 6 |
| `Gravitation.Relativity.Metrics.CoordinateMetric` | 6 |
| `Gravitation.Relativity.Modified.Lovelock.Contract5` | 6 |
| `Gravitation.Relativity.Modified.MassiveGravity.Basic` | 6 |
| `Gravitation.Relativity.Modified.Ostrogradsky` | 6 |
| `Gravitation.Relativity.Modified.Teleparallel.FTGravity` | 6 |
| `Gravitation.Relativity.Tensors.Maxwell.MaxwellStressEnergy` | 6 |
| `Gravitation.TeVeSFieldTheory` | 6 |
| `Gravitation.WeakCosmicCensorship.Symmetry` | 6 |
| `Gravitation.Relativity.General.InitialData.AnisotropicSlice` | 5 |
| `Gravitation.Relativity.General.InitialData.FlatSlice` | 5 |
| `Gravitation.Relativity.General.Kerr.KerrMetric` | 5 |
| `Gravitation.Relativity.General.Linearized.Basic` | 5 |
| `Gravitation.Relativity.General.Linearized.LorenzGauge` | 5 |
| `Gravitation.Relativity.General.Linearized.NewtonianPerturbation` | 5 |
| `Gravitation.Relativity.General.Linearized.TTWave` | 5 |
| `Gravitation.Relativity.General.Schwarzschild.Embedding` | 5 |
| `Gravitation.Relativity.Metrics.Conformal.ConformalMetric` | 5 |
| `Gravitation.Relativity.Modified.Galileon` | 5 |
| `Gravitation.Relativity.Modified.KaluzaKlein.KaluzaMiracle` | 5 |
| `Gravitation.Relativity.Modified.KaluzaKlein.TriangularFactorization` | 5 |
| `Gravitation.Relativity.Modified.MassiveGravity.VDVZ` | 5 |
| `Gravitation.Relativity.Tensors.Ricci.RicciScalar` | 5 |
| `Gravitation.Relativity.Tensors.Riemann.RiemannMetric` | 5 |
| `Gravitation.WeakCosmicCensorship.FlatSlice` | 5 |
| `Gravitation.WeakCosmicCensorship.GaussFormula` | 8 |
| `Gravitation.WeakCosmicCensorship.MetricInverse` | 5 |
| `Gravitation.Cosmology.FLRW.FriedmannCurvature` | 4 |
| `Gravitation.LinearizedWaveGauge` | 4 |
| `Gravitation.Relativity.General.Linearized.Laplacian3` | 4 |
| `Gravitation.Relativity.General.Linearized.LinearizedChristoffel` | 4 |
| `Gravitation.Relativity.General.Schwarzschild.SchwarzschildCurvature` | 4 |
| `Gravitation.Relativity.Modified.KaluzaKlein.GaugeTransform` | 4 |
| `Gravitation.Relativity.Tensors.Ricci.RicciTensor` | 4 |
| `Gravitation.Mathematics.Analysis.SecondDifference` | 3 |
| `Gravitation.Mathematics.Calculus.MatrixDeriv` | 3 |
| `Gravitation.Mathematics.GeneralizedKronecker` | 3 |
| `Gravitation.Relativity.General.Linearized.LinearizedRiemann` | 3 |
| `Gravitation.Relativity.Metrics.Christoffel` | 3 |
| `Gravitation.WeakCosmicCensorship.Bridge` | 3 |
| `Gravitation.WeakCosmicCensorship.Divergence` | 3 |
| `Gravitation.Divergence3D` | 2 |
| `Gravitation.KretschmannTotal` | 2 |
| `Gravitation.Mathematics.GraphDivergence` | 2 |
| `Gravitation.Relativity.General.Bianchi.Chart` | 2 |
| `Gravitation.Relativity.General.InitialData.CovariantDerivTensor2` | 2 |
| `Gravitation.Relativity.General.Linearized.LinearizedRicci` | 2 |
| `Gravitation.Relativity.Metrics.Conformal.NullVector` | 2 |
| `Gravitation.Relativity.Tensors.Einstein.EinsteinMetric` | 2 |
| `Gravitation.Relativity.Tensors.Maxwell.MaxwellFieldStrength` | 2 |
| `Gravitation.Relativity.Tensors.Reindexing` | 2 |
| `Gravitation.Relativity.Tensors.Ricci.RicciMetric` | 2 |
| `Gravitation.Relativity.Tensors.Riemann.RiemannCurvature` | 2 |
| `Gravitation.Relativity.Tensors.Tensor2` | 2 |
| `Gravitation.WeakCosmicCensorship.PairChart` | 2 |
| `Gravitation.WeakCosmicCensorship.TraceDerivative` | 2 |
| `Gravitation.ManifoldSobolev` | 1 |
| `Gravitation.Relativity.General.Linearized.LinearizedEinstein` | 1 |
| `Gravitation.Relativity.Tensors.PerfectFluidStressEnergy` | 1 |
| `Gravitation.Relativity.Tensors.Ricci.RicciCurvature` | 1 |
| `Gravitation.WeakCosmicCensorship.Weingarten` | 11 |
| `Gravitation.WeakCosmicCensorship.Bianchi` | 1 |
| `Gravitation.WeakCosmicCensorship.DevelopmentIsometry` | 1 |
| `Gravitation.WeakCosmicCensorship.Hamiltonian` | 1 |
| `Gravitation.WeakCosmicCensorship.Momentum` | 3 |
| `Gravitation.WeakCosmicCensorship.PairExchange` | 1 |
| `Gravitation.WeakCosmicCensorship.SmoothDevelopment` | 1 |
| **Total** | **2469** |

All 2346 declarations are `proved` against `{propext, Classical.choice, Quot.sound}`; the generated table is `Proof-Status.md`.

## B. Source format

This article is written in Markdown with LaTeX mathematics so that it can be read in the repository. For arXiv submission, `pandoc -f markdown -t latex 1-Einstein-Formalisation.md -o einstein.tex` produces a LaTeX manuscript; the mathematics is already in `$…$`/`$$…$$` form and needs no rewriting. Figures 1 and 2 are SVGs produced by `docs/figures/make_tidal_figure.py` and `docs/figures/make_kretschmann_figure.py`; `rsvg-convert -f pdf` converts each to the PDF that arXiv prefers.

## Where the development stands

A survey of the relevant repositories (November 2026) motivates the scope of
the first account.

| Repository | Contents | Physics / GR |
| --- | --- | --- |
| `anthropics/formal-math` | self-contained machine-checked projects (zeta zeros, 3SUM-APSP, ETH) | none |
| `anthropics/fermats-last-theorem` | complete machine-checked proof of Fermat's Last Theorem | none |
| `openai/ten-proofs` | machine-checked certificates for ten results | none |
| `openai/math` | 722 manuscripts, 162 with machine-checked proofs | none |
| `leanprover-community/physlib` | classical mechanics, EM, QFT, QM, relativity | special-relativistic kinematics and representation theory; a development branch adds the material reported here |
| HepLean | particles, gauge theory, spinors | not gravitation |
| `TataSatyaPratheek/mathematical-physics-lean` | dimension-parametric Einstein tensor and field equations | conditional on 365 unproved assumptions; the trust surface is the assumptions, not the derivations |
| QIQT (Zenodo 20837810) | conditional derivation of the field equations from an information bound | explicitly conditional |

Two conclusions follow. First, curvature *definitions* are not the bottleneck.
Second, no surveyed project proves that a black-hole metric solves the vacuum
equations: Schwarzschild appears, where it appears at all, as an unproved
claim. The gap is the passage from definitions to solutions, and that is what
this development addresses.
