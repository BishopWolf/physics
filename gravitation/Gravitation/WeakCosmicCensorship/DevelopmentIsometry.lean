/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.ChartCalculus
public import Gravitation.WeakCosmicCensorship.Spacetime

/-!
# Composition of development isometry witnesses

The uniqueness half of the Choquet–Bruhat–Geroch statement compares developments through
isometry witnesses: a smooth injective map that preserves the metric and fixes the initial slice.
This module proves that witnesses compose, which is the transitivity of that comparison.

## i. Overview

A witness from `D'` to `D` is a map `F : Coords → Coords` carrying `D'.U` into `D.U`, injective
there, smooth there, preserving `gip`, and fixing the slice.  Given a witness `G` from `D''` to `D'`
and a witness `F` from `D'` to `D`, the composite `F ∘ G` is a witness from `D''` to `D`.  The only
calculation is the chain rule for the Jacobian, `jac_comp`.

## ii. Key results

- `development_isometry_witness_comp` — Isometry witnesses compose

## iii. Table of contents

- A. Composition of witnesses

## iv. References

* Y. Choquet-Bruhat and R. Geroch, *Global aspects of the Cauchy problem in general relativity*,
  Comm. Math. Phys. **14** (1969), 329–335. [ref: cbg]
-/

@[expose] public section

open Set Filter Topology
open StrongCosmicCensorship

namespace WeakCosmicCensorship

/-! ## A. Composition of witnesses -/

/-- Isometry witnesses of developments compose. -/
theorem development_isometry_witness_comp {h k : Field3} {D D' D'' : Development h k}
    {F G : Coords → Coords}
    (hFmap : MapsTo F D'.U D.U) (hFinj : InjOn F D'.U)
    (hFsmooth : ContDiffOn ℝ (⊤ : ℕ∞) F D'.U)
    (hFmetric : ∀ x ∈ D'.U, ∀ v w : Coords,
      gip D'.g x v w = gip D.g (F x) ((jac F x).mulVec v) ((jac F x).mulVec w))
    (hFslice : ∀ x : Coords3, F (D'.ι x) = D.ι x)
    (hGmap : MapsTo G D''.U D'.U) (hGinj : InjOn G D''.U)
    (hGsmooth : ContDiffOn ℝ (⊤ : ℕ∞) G D''.U)
    (hGmetric : ∀ x ∈ D''.U, ∀ v w : Coords,
      gip D''.g x v w = gip D'.g (G x) ((jac G x).mulVec v) ((jac G x).mulVec w))
    (hGslice : ∀ x : Coords3, G (D''.ι x) = D'.ι x) :
    ∃ H : Coords → Coords,
      MapsTo H D''.U D.U ∧ InjOn H D''.U ∧ ContDiffOn ℝ (⊤ : ℕ∞) H D''.U ∧
      (∀ x ∈ D''.U, ∀ v w : Coords,
        gip D''.g x v w = gip D.g (H x) ((jac H x).mulVec v) ((jac H x).mulVec w)) ∧
      (∀ x : Coords3, H (D''.ι x) = D.ι x) := by
  refine ⟨F ∘ G, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hFmap (hGmap hx)
  · intro x hx y hy hxy
    apply hGinj hx hy
    apply hFinj (hGmap hx) (hGmap hy)
    simpa [Function.comp_apply] using hxy
  · exact hFsmooth.comp hGsmooth hGmap
  · intro x hx v w
    have hx' : G x ∈ D'.U := hGmap hx
    have hFdiff : DifferentiableAt ℝ F (G x) :=
      (hFsmooth.contDiffAt (D'.spacetime.isOpen.mem_nhds hx')).differentiableAt (by simp)
    have hGdiff : DifferentiableAt ℝ G x :=
      (hGsmooth.contDiffAt (D''.spacetime.isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [hGmetric x hx v w, hFmetric (G x) hx' ((jac G x).mulVec v) ((jac G x).mulVec w)]
    rw [jac_comp F G x hFdiff hGdiff]
    simp only [Function.comp_apply, Matrix.mulVec_mulVec]
  · intro x
    simp only [Function.comp_apply, hGslice x, hFslice x]

end WeakCosmicCensorship
