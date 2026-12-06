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
- `build_repo_map.py` — Regenerates `docs/Repo-Api-Map.json`, the machine-readable map of the repository.
- `check_census.sh` — Checks that the declaration census in docs/Formalisation-Census.md
- `check_doc_names.sh` — Check that every declaration name written in the front matter exists.
- `check_figures.sh` — Check that every figure script reproduces the committed SVG.
- `check_messages.sh` — Fail unless `lake build` is silent.
- `check_vendor_sync.sh` — Fail if the vendored copy of the Physlib `gravity` branch has drifted.
- `gate_solution.py` — Fetch a published prove2me statement and compile the solution against it.
- `proof_status.sh` — Maintains the proof-status table in Proof-Status.md.
- `subagent.py` — Builds a task-scoped context bundle, hands it to a configured command, runs the gates, and starts the poller.
- `watch_platform.py` — Watches submissions and publish jobs to a JSON report, in its own process.

## Delegating a task

`subagent.py bundle` writes `.subagent/<slug>/task.md` and `context.json`: the task, the modules
that matter with the declarations to read first, the gates, the conventions and the traps, all taken
from `docs/Repo-Api-Map.json`. `subagent.py run --cmd "... {bundle}"` builds the same bundle and
executes the command with the directory substituted, so any model or CLI can consume it.
`subagent.py verify` runs every gate and reports each exit status, which is the only thing that
makes a delegated result acceptable.

The tool does not call a model itself: it is the hand-off and the check, not the subagent.

### Polling

Nothing in a session may block on the platform. `subagent.py poll --submission <uuid> --publish-job
<uuid>` starts `watch_platform.py` detached, which refreshes the token once, reads each item on an
interval, and rewrites `.subagent/platform-status.json` after every round; it stops when every item
resolves or the timeout expires. The session reads that file when it wants to know, and is never
woken by it.

The library's own build and lint checks are the ones in `../AGENTS.md`; these
scripts are the repository-level ones that sit around them.
