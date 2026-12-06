# Documents

## Goal

Record what the formalisation is for, what it has reached, and what it is
waiting on, so that a human or an agent can pick up the work without the
conversation that produced it.

## Objectives

- Keep the narrative documents below in step with the library in
  `../gravitation/`.  A document that describes a result the library does
  not contain is stale, and staleness is a defect.
- `Task-List.md` is the live record of the targets: for each one, its
  platform id, its status, and the definitions and lemmas it assumes.
- `references.bib` holds the bibliography; a reference written in a module
  doc as `[ref: key]` must have an entry here.

## The documents

- `0-Accounts.md` — How the Accounts Fit Together
- `1-Einstein-Formalisation.md` — The Einstein Field Equations, Formalised
- `2-Cauchy-Problem.md` — The Initial-Value Problem for the Einstein Equations
- `3-CBG-Theorem.md` — The Choquet–Bruhat–Geroch Theorem
- `4-Modified-Theories.md` — Modified Theories of Gravity, Formalised
- `Constraint-Solving.md` — The Einstein Constraint Equations on Compact Three-Manifolds: A Formalisation Plan
- `Formalisation-Census.md` — Formalisation census and source format
- `QUANTUM-GRAVITY-MAPPING.md` — Which modified-gravity theory matches which quantum-gravity approach?
- `Kaluza-Klein-Tasks.md` — The Kaluza–Klein programme: tasks K1–K7
- `Einstein-Cartan-Tasks.md` — The Einstein–Cartan programme: tasks EC1–EC5
- `Ashtekar-Tasks.md` — The Ashtekar programme: tasks A1–A5
- `Gauge-Gravity-Tasks.md` — The gauge/gravity programme: tasks GG1–GG5
- `Task-List.md` — Everything Not Yet Achieved

`figures/` holds the scripts and their generated figures; `scripts/check_figures.sh`
verifies that each committed figure is reproduced by its script.
