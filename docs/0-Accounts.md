# How the Accounts Fit Together

*Index to the series*

**Alex Vergara Gil**

3 December 2026

> **What this is.** A one-page guide to the four accounts, the plan that
> accompanies them and the list of what remains. It answers one question: which
> document contains the thing you are looking for.

---

## 1. The four accounts

Each account has one goal, and each states it in its first section. Nothing that
belongs to another account is claimed in it.

| Account | The question it answers | Starts from | Stops at |
| --- | --- | --- | --- |
| 1. *The Einstein Field Equations, Formalised* | Given this line element, does it solve the field equations, and what geometry does it describe? | a metric and its inverse | closed-form curvature, horizon-regular charts, conservation, a numerical check of every closed form |
| 2. *The Initial-Value Problem for the Einstein Equations* | What must initial data satisfy, what does a Cauchy theorem have to supply, and which developments are actually constructed? | the ADM constraints on a slice | the geodesic and wave Cauchy problems, isotropic data at every curvature, Bianchi I data, one inhomogeneous time-symmetric slice |
| 3. *The Choquet–Bruhat–Geroch Theorem* | What would an existence theorem for arbitrary data require, and how much of it is here? | the theorem, in smooth and Sobolev form | six layers and seven milestones, each with a scope and an acceptance criterion |
| 4. *Modified Theories of Gravity, Formalised* | What would it take for an alternative to count as a field theory here, and how far does each get? | one promotion standard, V1–V5 | sixteen verdicts, none of them promoted |

Two further documents are not accounts. *The Einstein Constraint Equations on
Compact Three-Manifolds* is a plan for one layer of the third account, the
elliptic problem of solving the constraints; it is a companion, not a fifth
account. *Everything Not Yet Achieved* is the task list: the union of the open
items of all four accounts, with the statement that would close each one.

## 2. How they depend on each other

| From | To | What passes between them |
| --- | --- | --- |
| account 1 | account 2 | the curvature calculus and the extrinsic curvature of the coordinate-time slices, which account 2 uses to evaluate its data |
| account 1 | account 3 | the exact solutions, which appear as milestone M6: each one is checked to satisfy the field equations and to agree with its own initial slice |
| account 2 | account 3 | the wave model (M0), the FLRW developments at every spatial curvature (M3, M4), and the box Sobolev theory (M2) |
| account 3 | accounts 1 and 2 | the decomposition that names what each of them leaves open, and the order in which the gaps have to be closed |
| account 4 | account 1 | the tensor machinery and the explicit solutions; no alternative is promoted to a field theory |
| constraint plan | account 3 | layer C2 alone: the conformal split and the Sobolev interface |
| task list | all of them | every open item, numbered, with its acceptance criterion |

The dependencies are acyclic if account 3 is read last: it is the only document
that quantifies over developments rather than over solutions in a chart, and
everything it needs from the others is already established there. Read in the
other direction, account 3 tells a reader of accounts 1 and 2 exactly which of
their results are load-bearing for an existence theorem and which are checks.

## 3. Reading paths

- **A line element and its curvature.** Account 1, Sections 2 to 7. The
  numerical cross-check is Section 8 and can be read on its own.
- **What is missing for a genuine Cauchy theorem.** Account 2, Section 5 ends
  with the three deficiencies, which the task list states as T9, T3 and T4;
  account 3, Sections 3 to 6 turns them into layers with acceptance criteria.
- **The gaps as work items.** *Everything Not Yet Achieved*, which adds nothing
  to the accounts but orders their open statements by dependency.
- **Alternatives judged consistently.** Account 4, Section 2 for the standard
  and Section 5 for the verdicts. The per-theory sections say what each theory
  already carries.
- **The elliptic layer in detail.** *The Einstein Constraint Equations on
  Compact Three-Manifolds*, which is the only one of these documents that is a
  plan rather than a record.

## 4. What is shared

One numerical pass underlies accounts 1 and 2: the same double-precision
evaluation of the tensors from the same metrics. Account 1 uses it on the
curvature of the exact solutions, account 2 on the extrinsic curvature and the
constraint combinations of their slices, and account 3 quotes those numbers
without adding any of its own. The pass is described once, in account 1, and its
initial-data rows in account 2; both accounts say plainly that it is a
regression test and not evidence for a theorem.

The promotion standard of account 4 is independent of the other three. It was
chosen so that a verdict does not depend on how much of a theory happens to be
formalised, only on which of the five criteria are met.
