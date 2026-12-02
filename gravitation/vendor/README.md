# Vendored copy of the Physlib `gravity` branch

This directory is a **temporary source copy** of the general-relativity
development that lives on the unmerged `gravity` branch of Physlib. The proofs
and the `GeneralRelativity` namespace are unchanged; only module paths are
rewritten from `PhyslibAlpha.*` to `Gravitation.*`, because Lake maps
`PhyslibAlpha.*` to the dependency's own library globs and the vendored files
would otherwise be located in the upstream checkout (where they do not exist).

## Provenance

| | |
| --- | --- |
| Upstream project | [leanprover-community/physlib](https://github.com/leanprover-community/physlib) |
| Branch | `gravity` (`origin/gravity` of the author's fork) |
| Commit | `2aad903754d14c2bdb5db837b6184131210efb52` (branch tip) |
| Copied | 2 December 2026 |
| Scope | `PhyslibAlpha/Relativity/General/` (including the `InitialData/`, `Bianchi/`, `Kerr/`, `Linearized/` and `Schwarzschild/` subdirectories, including `Schwarzschild/IncompressibleSphere.lean`), `PhyslibAlpha/Relativity/Metrics/`, `PhyslibAlpha/Relativity/Modified/`, `PhyslibAlpha/Relativity/Tensors/{Tensor2,PerfectFluidStressEnergy,Riemann/Riemann*,Ricci/Ricci*,Einstein/Einstein*,Maxwell/Maxwell*}.lean`, `PhyslibAlpha/Cosmology/FLRW/`, and the shared helpers the refactor moved out of the relativity tree: `PhyslibAlpha/Mathematics/Analysis/SecondDifference.lean`, `PhyslibAlpha/Mathematics/Calculus/CoordDeriv.lean`, `PhyslibAlpha/Mathematics/GeneralizedKronecker.lean`, `PhyslibAlpha/Mathematics/GraphDivergence.lean`, and `PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/NewtonianGravity.lean` |
| Rewrites | `PhyslibAlpha.{Relativity,Cosmology,Mathematics,ClassicalMechanics}.` → `Gravitation.*`, and imports of modules kept as local shadows are redirected to their `Gravitation.*` module |
| Local patch | none: the branch dropped `ReferenceFrame.IsMetricConserved` itself in `296991d`, so the earlier `Modified/MOND.lean` compatibility patch is no longer needed |

`Schwarzschild/IncompressibleSphere.lean` **is** copied: the branch moved it to
the `GeneralRelativity.Schwarzschild` namespace, which the pinned Physlib master
does not have. The vendored files are otherwise unchanged from the branch
commit, including their Apache-2.0 headers; the rest of this repository is MIT.
There are 94 vendored Lean modules in total: 34 under `Relativity/General`, 9
under `Relativity/Metrics`, 27 under `Relativity/Modified`, 14 under
`Relativity/Tensors`, 5 under `Cosmology/FLRW`, 4 under `Mathematics`, and 1
under `ClassicalMechanics/OrbitalMechanics`.

The `physlib` requirement in `gravitation/lakefile.toml` therefore points at
Physlib **master** (`0674d615`, the merge base the vendored modules were written
against), not at the unmerged branch. Nothing in the build depends on the branch
remaining available.

## Why

The branch is not merged upstream, so a git dependency on it would make the
build depend on a personal fork and a moving ref. Vendoring the branch's
sources keeps the proofs auditable and the build reproducible; the axiom audit
covers the vendored tree as well as the local module.

`scripts/check_vendor_sync.sh` runs in CI: it fetches the branch, fails if its
tip differs from `REVISION`, and diffs every vendored file against the branch
after applying the same import rewrites, so this copy cannot drift unnoticed.

## Removal once merged

1. Delete `gravitation/vendor/`.
2. Delete the `[[lean_lib]]` block `GravitationVendor` from
   `gravitation/lakefile.toml` (and its `srcDir = "vendor"`).
3. Switch the imports in `gravitation/Gravitation.lean` from
   `Gravitation.Relativity.General.*`, `Gravitation.Relativity.Metrics.*`,
   `Gravitation.Relativity.Modified.*`, `Gravitation.Relativity.Tensors.*`,
   `Gravitation.Cosmology.*`, `Gravitation.Mathematics.*` and
   `Gravitation.ClassicalMechanics.*` back to the corresponding `PhyslibAlpha.*`
   paths (the already-merged `IncompressibleSphere` line is unchanged).
4. Change the `physlib` requirement to a revision that contains all vendored
   subtrees (upstream master after the merge).
5. Run `lake update physlib && lake build`, then `scripts/audit_axioms.sh` and
   `scripts/proof_status.sh`.
6. Delete this README.

The namespace and every theorem name are already the upstream ones, so no other
Lean source changes.