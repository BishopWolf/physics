# Scripts

## Goal

Make the state of the repository checkable by a command rather than by
reading, so that an agent can verify what it claims before it commits.

## Objectives

- Every check that a commit must satisfy is a script here, exits non-zero on
  failure, and is run before the commit rather than after it.
- A script checks one thing and prints what it found; it does not repair.

## The scripts

- `audit_axioms.sh` — Axiom audit for the Lean development and its Physlib dependency.
- `check_census.sh` — Checks that the declaration census in docs/Formalisation-Census.md
- `check_doc_names.sh` — Check that every declaration name written in the front matter exists.
- `check_figures.sh` — Check that every figure script reproduces the committed SVG.
- `check_messages.sh` — Fail unless `lake build` is silent.
- `check_vendor_sync.sh` — Fail if the vendored copy of the Physlib `gravity` branch has drifted.
- `gate_solution.py` — Fetch a published prove2me statement and compile the solution against it.
- `proof_status.sh` — Maintains the proof-status table in Proof-Status.md.

The library's own build and lint checks are the ones in `../AGENTS.md`; these
scripts are the repository-level ones that sit around them.
