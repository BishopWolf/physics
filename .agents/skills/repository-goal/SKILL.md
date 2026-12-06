---
name: repository-goal
description: The goal and working rules of the physics repository: produce publishable prove2me material while keeping the Lean library ready for Physlib's gravity branch. Use before starting or packaging any T30/T31 target.
type: skill
tags: [repository, prove2me, physlib, lean, t30, t31]
---

# Repository goal

This repository exists to produce **publishable material for prove2me** while maintaining a Lean
library intended for [Physlib](https://github.com/leanprover-community/physlib) on its `gravity`
branch. The library is vendored under `gravitation/vendor/Gravitation/` until that branch merges;
the copy, not a rewrite, is what moves upstream.

## The four directories

| Directory | Role |
| --- | --- |
| `gravitation/` | the lake package and library (`Gravitation.*`); the only Lean code the repository builds |
| `Definitions/` | one `Def_*.lean` per platform definition bundle a prove2me target imports |
| `Theorems/` | one `Thm_*.lean` per platform target, statement only, ending in `:= by sorry` |
| `Solutions/` | one `Sol_*.lean` per target, sorry-free, ends in root `theorem solution` |

`Solutions/README.md` records the submission id of every platform object; `docs/Task-List.md` is
the live target ledger. The three platform directories compile against Lean v4.33.1 and Mathlib
`0df444a`, not the library toolchain (v4.36), so a library proof is not automatically a solution.

## Working order

1. Pick one small, statable target from `docs/Task-List.md`; do not bundle the Gauss/Codazzi
   assembly into one proof.
2. Prove it in the library first, split into lemmas with meaning, and keep `lake build` silent.
3. Package a standalone `Solutions/Sol_*.lean` against `Definitions/` only. It must end in
   `theorem solution` with the exact target statement and no `sorry`.
4. Compile the solution from `gravitation/` with the absolute path, because the repository root has
   no lakefile:
   `cd gravitation && lake env lean /Data/GIT/physics/Solutions/Sol_*.lean`.
5. Submit, poll, and update `Solutions/README.md` and `docs/Task-List.md` in the same change.

## Commit rule

Treat each completed target or library change as its own task, and commit it before starting the
next one.  One commit per task, containing only that task's files; do not batch several targets,
docs updates, and skill edits into one end-of-session commit.  A publishable object's commit
includes its `Theorems/` and `Solutions/` files and its ledger rows.

## Checks that gate a library change

`cd gravitation && lake build` silent; then
`scripts/check_messages.sh`, `scripts/audit_axioms.sh`, `scripts/check_census.sh`,
`scripts/proof_status.sh --check`, `scripts/check_doc_names.sh`. No `sorry`, `admit`, or new axiom.
The vendor tree is read-only.

## Pitfalls

- Heartbeats must stay small: split a proof rather than raising `maxHeartbeats`. A 4M-heartbeat
  draft is not publishable material.
- `module` files do not unfold non-public Mathlib instances; if a port needs them, say so and use a
  deliberate convention rather than silently switching to plain `import`.
- The platform has `autoImplicit = false`: every variable of `solution` must be bound explicitly.
- The platform theorem file's `sorry` is only a statement placeholder; never submit it.
- Numerical checks use complex-step derivatives and vectorised `numpy`, not nested finite
  differences or `sympy`; check index placement before formalising.

## Where the durable notes are

`~/.claude/projects/-Data-GIT-physics/memory/` holds the session notes
(`2026-12-06-gauss-lowered-status.md`, `2026-12-06-wcc-first-pair-antisymmetry.md`) and the
`prove2me-submission` skill. The same skill is installed at
`.agents/skills/prove2me-submission/SKILL.md` so it is discoverable from the repository.
