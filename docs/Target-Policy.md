# Target policy

## The rule

Publish **many small targets**, not a few large ones. Every step that is a statement in its own right
gets its own published target, with its own id. A long proof is not a target; it is a sequence of
targets whose last one is the result somebody cares about.

This is the standing rule for everything sent to prove2me from this repository.

## Why

- A long proof hides its unsolved steps. A statement the size of one lemma can be proved, checked and
  accepted on its own, and the record then says exactly how far the work reaches.
- A failure inside a long proof is a failure of the whole target; a failure inside a small target
  localises to that step and leaves the rest of the chain standing.
- Small statements can be checked against a computation before they are published, which is the only
  defence against a mis-signed or mis-indexed statement.
- A chain of small targets can be assembled at the end, and the assembly is short because every
  ingredient is already a theorem.

## How to apply it

1. Before writing a proof, list its immediate steps. Each step that says something independently true
   becomes a target; each step that is only bookkeeping stays inside the proof of one.
2. A target should be small enough to prove in one session and its statement checkable by a direct
   computation.
3. State hypotheses minimally and explicitly: no hypothesis that assumes the conclusion, no
   existential standing in for data that has to be differentiated.
4. Check the statement numerically or symbolically against the exact definitions, and record the check
   next to the id in `Task-List.md`. A symbolic check at one point is evidence, not proof, and the
   record says so.
5. Check the name against what is already published before submitting; do not publish a restatement of
   an existing target.
6. Publish the statement first, then prove it, then submit the proof. Publication and proof are
   different acts: a published target is a claim, not a result.

## The current chain

The constraint theorem `WeakCosmicCensorship.gauss_codazzi_constraints_smooth` (`4061c4e`) was the
first casualty of the old habit: it was published as one statement whose proof hid six unsolved steps.
Those steps are now targets of their own (Gauss, Codazzi, first-pair antisymmetry, scalar contraction,
trace derivative, vacuum contractions), and the algebraic steps underneath them are targets too
(inverse-metric symmetry, the delta relation, metric compatibility, symmetry of the covariant
derivative, the two antisymmetries of the curvature). See `Task-List.md` for the ids and statuses.

What remains after that decomposition is the assembly, and the assembly is the only place where a
long proof is still acceptable — because every line of it is an invocation of a published target.
