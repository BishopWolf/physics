# physics — a Lean 4 formalisation of gravitation

General relativity is usually presented through its curvature tensors, but the
physical content of a solution lies in the passage from a line element to the
field equation it satisfies — and in knowing which solutions exist, and which
initial data may be developed. This repository formalises that content in Lean 4,
at the level of coordinates and components: a metric is written down, its
connection and curvature are computed from it, and the field equation it solves
is proved. The objects are components in a chart, which is what a physicist
writes on paper; the coordinate-free formulation is not attempted.

Alongside the proofs there is a double-precision Vulkan compute pass that
evaluates the same tensors from the same metrics on a lattice and compares them
with the closed forms. It is a regression test for the implementation and for
the closed forms, never evidence for a theorem: finite differences say nothing
about an analytic solution.

Nothing here formalises general relativity end to end. An existence theorem for
arbitrary initial data is not proved; it is stated, decomposed into layers with
acceptance criteria, and worked on. The gap is named everywhere it occurs rather
than hidden.

The development is maintained in
[Physlib](https://github.com/leanprover-community/physlib) on its `gravity`
branch and vendored here until that branch is merged, so the proofs live under
`gravitation/vendor/Gravitation/` with module paths of their own; removing the
copy and restoring the `PhyslibAlpha.*` imports is the whole migration, and
`gravitation/vendor/README.md` has the steps.

## Repository layout

Four directories, four different jobs: nothing is stored twice and no directory
holds what belongs to another.

| Directory | Holds |
| --- | --- |
| `gravitation/` | the library: `Gravitation.*` and the vendored `gravity` branch, the only Lean code the repository builds, and the part headed for Physlib |
| `Definitions/` | one file per platform definition (`Def_*.lean`): the definitions a prove2me target imports |
| `Theorems/` | one file per platform theorem (`Thm_*.lean`): the formal statement alone, ending in `:= by sorry` |
| `Solutions/` | one file per platform theorem (`Sol_*.lean`): the proof, sorry-free, and the longer development artefacts |

The three `Def_`/`Thm_`/`Sol_` directories are the record of what was sent to
[prove2me](https://prove2.me) and compile against the platform environment
(Lean v4.33.1, Mathlib `0df444a`), not against the library's toolchain; each has
a `README.md` stating its scope, and `Solutions/README.md` carries the status of
every platform object.

## The four accounts

The written record is four accounts. Each is one story with one goal, stated in
its first section, and each claims nothing that belongs to another. The index,
the dependencies between them and the reading paths are in
[`docs/0-Accounts.md`](docs/0-Accounts.md).

### 1. The Einstein Field Equations, Formalised

[`docs/1-Einstein-Formalisation.md`](docs/1-Einstein-Formalisation.md)

**Goal.** Given this line element, does it solve the field equations, and what
geometry does it describe? From a metric and its inverse, through the connection,
the Riemann, Ricci, scalar and Einstein tensors, to the closed forms, the limits
and the charts in which the geometry is regular.

**Status.** Closed for the solutions it treats: Schwarzschild,
Schwarzschild–de Sitter for general Λ, Kerr, Reissner–Nordström, FLRW, the
ingoing Eddington–Finkelstein chart, the Kruskal–Szekeres chart, the Weyl
decomposition for every Λ, and the linearised Einstein tensor. The interior
sphere is the exception: its metric and its junction to the exterior are
formalised, but its Einstein tensor is not, so the field equations are only
checked numerically.

### 2. The Initial-Value Problem for the Einstein Equations

[`docs/2-Cauchy-Problem.md`](docs/2-Cauchy-Problem.md)

**Goal.** What must initial data satisfy, what does a Cauchy theorem have to
supply, and which developments are actually constructed?

**Status.** Partial. The constraints are derived and evaluated on explicit data,
the geodesic and the linear wave Cauchy problems are theorems, and the isotropic
family is developed at every spatial curvature and for any constraint-satisfying
initial data. Bianchi I data and one spatially inhomogeneous time-symmetric
slice are evaluated but not developed: constructing an inhomogeneous
development is the open physics of this account.

### 3. The Choquet–Bruhat–Geroch Theorem

[`docs/3-CBG-Theorem.md`](docs/3-CBG-Theorem.md)

**Goal.** What would an existence theorem for arbitrary data require, and how
much of it is here?

**Status.** Stated, not proved. The theorem is written in smooth and in Sobolev
form, and its six layers are separated, each with the scope it is met at and an
acceptance criterion that would close it. The layers are met only at model
scope — coordinate charts, a wave model, isotropic data — and the composition
of the six into the theorem is itself an open item.

### 4. Modified Theories of Gravity, Formalised

[`docs/4-Modified-Theories.md`](docs/4-Modified-Theories.md)

**Goal.** What would it take for an alternative to count as a field theory here,
and how far does each get?

**Status.** The promotion standard is stated and sixteen verdicts are recorded
against it; none of the sixteen is promoted. The field equations of the
candidates are formalised at the level the standard asks for, and the
post-Newtonian parameters, the stability analysis and the cosmological tests
that promotion additionally needs are open.

## What remains

[`docs/Task-List.md`](docs/Task-List.md) is the canonical list: every open item,
numbered, with the statement that would close it and the work already done
towards it. The gaps named in the four accounts above are its sections, and the
theorem is not one item among them but the composition of the first six.

## Layout

The repository follows the layout prove2me uses for a project: definitions,
statements and proofs sit in three top-level folders, each file named after the
project and the module it belongs to.

| Folder | Contents |
| --- | --- |
| `Definitions/` | The definition bundles published to prove2me, `Def_<Project>_<Module>.lean`, each a self-contained file of definitions with no theorem in it |
| `Theorems/` | The statements of the open targets on prove2me, `Thm_<Project>_<name>.lean`; empty at present, since a statement of T27–T32 needs the framework it is written against |
| `Solutions/` | The self-contained proof artefacts, `Sol_<Project>_<name>.lean`, each checked on its own and independent of the library |
| `gravitation/` | The Lean library, its vendored upstream copy and the Vulkan pass |
| `docs/`, `scripts/` | The four accounts and the checks |

The library modules under `gravitation/Gravitation/` remain one lake package:
prove2me uploads such a package as a project folder, and a file per declaration
would break the build and the import lists the upstream split waits on (T22).

## Building and checking

```sh
cd gravitation && lake exe cache get && lake build
```

The build uses no `sorry`, no `axiom` and no `True`-valued fields; the axiom
audit, the declaration census and the build-silence check are run by
`scripts/audit_axioms.sh`, `scripts/check_census.sh` and
`scripts/check_messages.sh`, and the declaration names written in the front
matter by `scripts/check_doc_names.sh`. The per-declaration audit is in
[`Proof-Status.md`](Proof-Status.md), regenerated by
`scripts/proof_status.sh`, and the survey that motivates the scope is
[`STATUS.md`](STATUS.md).

The numerical pass builds with `make` in `gravitation/vulkan` and runs as
`./gr_vulkan shaders/tensor.comp.spv`; it needs an ICD and a device with
double-precision support, and exits nonzero if a case exceeds its tolerance.
[`gravitation/vulkan/README.md`](gravitation/vulkan/README.md) records the
checks, both device columns, and which case each account quotes.

## Licence

MIT — see [LICENSE](LICENSE). Copyright (c) 2026 Alex Vergara Gil.
