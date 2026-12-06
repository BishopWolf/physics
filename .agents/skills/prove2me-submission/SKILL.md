---
name: prove2me-submission
description: Submit a proved Lean theorem to prove2me correctly the first time — right multipart field, the required `theorem solution`, and the poll/PATCH steps. Use whenever a submission is rejected as a wrong answer or a compile error about a missing file.
type: skill
tags: [prove2me, lean, submission, workflow]
---

# Submitting to prove2me without a rejected round trip

Hard-won from two failed submissions (T28) before an accepted one.

## The two mistakes, and their exact error strings

| Error seen | Cause | Fix |
| --- | --- | --- |
| `A .lean file is required (multipart field 'file')` | form field named `solution` | use `-F "file=@Sol.lean"` |
| `Your proof does not match the target type: Unknown identifier 'solution'` | file had only the FQN theorem, or `theorem solution` was declared **inside** `namespace WeakCosmicCensorship` (so its name is `WeakCosmicCensorship.solution`) | add a root `theorem _root_.solution` whose **type is the target statement**; inside the namespace write exactly `theorem _root_.solution`, not `theorem solution` |

`autoImplicit` is `false` on the platform, so every variable of `solution` must be bound
explicitly — nothing may arrive implicitly, including `solution` itself in a statement.

The verifier looks up the **root** name `solution`.  A file that opens
`namespace WeakCosmicCensorship` and then writes `theorem solution` defines
`WeakCosmicCensorship.solution`, which is not found; the submission is rejected with
`Unknown identifier 'solution'`.  Use `theorem _root_.solution` inside the namespace.

**Gate before submitting.**  Run

```bash
scripts/gate_solution.py <theorem_id> Solutions/Sol_<name>.lean
```

It fetches the exact stored `formal_statement`, checks that the file declares
`theorem _root_.solution`, replaces `:= by sorry` with `:= by exact solution <explicit binders>`,
prepends the solution, and compiles the result in `../prove2me_workspace`.  Exit 0 is the gate;
a solution file that compiles on its own is not a gate.  The negative control is a namespaced
`theorem solution`, which the script rejects before compiling.

## Working recipe

1. **Definitions first.** `POST /api/v1/submit-definition` with `definition_name`,
   `definition_title`, `definition`, `natural_language_statement`; poll
   `GET /api/v1/publish-jobs/{job_id}` until `PUBLISHED`. A problem statement may only use
   names the platform can import, so a missing preamble bundle means re-issuing on our own
   definitions (as with T29).
2. **Proof in a scratch solution file** that imports the same `Definitions.*` modules the
   platform theorem file imports. Ordinary imports of our own repo are not available.
3. **Bridge definitional copies.** A local scratch namespace whose definitions are copies of
   the preamble ones is bridged by `rfl`, e.g.
   `rw [show FQN.kretschmann (FQN.schwarzschild M) x = SCC.kretschmann (SCC.schwarzschild M) x from rfl]`.
   This only works when the bodies are literally identical.
4. **End the file with the target in verifier form:**
   ```lean
   theorem solution (M : ℝ) (hM : 0 < M) (x : Coords) (hx : x ∈ someSet M) :
       kretschmann (schwarzschild M) x = rhs :=
     x_y_z M hM x hx
   ```
   Same order of binders and same statement as the target, no `sorry`, axioms limited to
   `propext`, `Classical.choice`, `Quot.sound` (check with `#print axioms`).
5. **Submit:**
   ```bash
   curl -s -X POST "$BASE/verify" -H "Authorization: Bearer $TOK" \
     -F "theorem_id=<uuid>" -F "file=@Solutions/Sol.lean"
   ```
   Poll `GET /api/v1/submissions/{id}` — not `/submission/{id}`, which is a 404. Verification
   takes about 2–3 minutes; `WA` carries the compiler message in `error_message`.
6. **Explain afterwards:** `PATCH /api/v1/submissions/{id}` with `{"explanation": ...}`,
   written as a section of a math paper (statement, what each layer proves, how the code maps
   onto it), not a tactic transcript.

## Choosing a target that can actually be finished

Before committing, check the ingredients already exist: repo lemmas can supply a whole side of
an identity (T28's frame value came from `ElectricWeyl.kretschmann_scalar_total`, leaving only
the coordinate side and an arithmetic bridge). Prefer that over starting a multi-stage
formalisation, and never submit a target whose proof does not exist yet.
