# Theorem statements published on prove2me

One file per platform theorem, named `Thm_<theorem_name>.lean`, holding the formal
statement exactly as it stands on the platform.  The body is `sorry`: the content
of a target is its statement, and its proof, when there is one, is in
`../Solutions/`.

## Goal

Keep a readable, diffable copy of every statement that has been published, so that
what the platform holds can be audited from the repository, and so that a change
of a statement leaves a trace here.

## Objectives

- One file per published theorem, named after the theorem name with `.` replaced
  by `_` and prefixed `Thm_`.
- The statement is the published one, character for character, with the preamble
  the platform uses: `import Mathlib`, the definition files it needs, then
  `open Set StrongCosmicCensorship` (omitting the `open` makes the statement
  fail to elaborate on the platform, because `Coords` and `MetricField` are
  namespaced).
- Record the outcome of each target in `../docs/Task-List.md` and in
  `../Proof-Status.md`: id, status, and what is still assumed.

## Rules

- A statement found to be false as published is **deprecated on the platform**,
  not quietly edited: publish the corrected statement under a new name, rename
  the file here, and record both ids in `../docs/Task-List.md`.  This has already
  happened once, with the Gauss equation, whose intrinsic term carried its first
  index up while the ambient side was lowered.
- Never submit a statement whose sign or truth has not been checked against a
  computation.  The check goes in the record, next to the id.
- Do not write PR descriptions; `../AGENTS.md` reserves them for a human.

## Granularity

Targets are small: one step each, provable in one session, checkable by a computation. The rule and
its rationale are in `../docs/Target-Policy.md`; it governs everything published from now on.
