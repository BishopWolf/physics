/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib
public import Gravitation.WeakCosmicCensorship.ChartCalculus
public import Gravitation.WeakCosmicCensorship.GaussFormula
public import Gravitation.WeakCosmicCensorship.MetricCompatibility
public import Gravitation.WeakCosmicCensorship.Spacetime
public import Gravitation.WeakCosmicCensorship.TraceDerivative

/-!
# The Gauss relations and the pullback-curvature bridge

The pointwise Gauss formula and Gauss relation of a `C²` embedded slice, the inverse-metric frame
decomposition they are proved from, and the bridge that rewrites the Riemann tensor pulled back
along the slice in terms of `connD` and the slice derivative of the Jacobian.

## i. Overview

The Gauss relations identify the ambient curvature contracted with the slice frame with the
intrinsic curvature of the induced metric plus the quadratic term in the second fundamental form.
Both directions are proved here from the ambient inverse metric written in the frame formed by the
three Jacobian columns and the unit normal, `g⁻¹ = J h⁻¹ Jᵀ - n nᵀ`, whose entries are the cofactor
normal.  The bridge states what the derivative half of the same identity costs: since `connD`
already carries second derivatives of the embedding, the identity cannot be obtained by
differentiating `connD` at `ContDiffAt 2`, so the first derivatives of the Jacobian are kept
separate and the two halves -- the `∂Γ` terms and the `ΓΓ` terms -- are contracted independently.

## ii. Key results

- `gauss_formula` -- the ambient covariant derivative of the Jacobian splits into the induced
  Christoffel term and the second fundamental form
- `gauss_relation` -- the ambient curvature paired with the frame is the induced Christoffel symbol
  contracted with the induced metric
- `gauss_secondFundForm` -- the second fundamental form from the ambient connection
- `ginv_eq_inducedMetric_sub` -- the inverse metric in the slice frame
- `pd3_christoffel3` -- the chart derivative of a slice Christoffel symbol, by the product rule,
  with the differentiability it needs as an explicit hypothesis
- `riemann_derivative_contraction` -- the `∂Γ` half of the bridge
- `riemann_quadratic_contraction` -- the `ΓΓ` half of the bridge
- `riemann_pullback_eq_connD_values` -- their assembly
- `sum_jac_mul_pd` -- one derivative slot folded against its frame column
- `riemann_pullback_two_legs` -- the curvature pulled back along two frame legs
- `connDD` -- the second covariant derivative of the frame along the slice

## iii. Table of contents

- `A. Frame decomposition of the inverse metric`
- `B. The Gauss formula and relation`
- `C. The pullback-curvature bridge`

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984. [ref: wald_gr]
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*, Cambridge, 2004. [ref: poisson_toolkit]
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, ch. VII.
-/

@[expose] public section

open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix

namespace WeakCosmicCensorship

lemma sum_rotate4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

lemma sum6_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ C : Fin 4,
      f A B E F D C)
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          f A B C D E F := by
  rfl

def swap4 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun x := (x.2.2.1, x.2.2.2, x.1, x.2.1)
  invFun x := (x.2.2.1, x.2.2.2, x.1, x.2.1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c d a b := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv swap4 _ _ (by intro x; rfl)

def perm4 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun x := (x.2.2.1, x.2.2.2, x.2.1, x.1)
  invFun x := (x.2.2.2, x.2.2.1, x.1, x.2.1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_perm (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c d b a := by
  simp only [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp perm4 _).symm

lemma sum_comm_inner {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_comm

lemma sum_comm_34 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
        = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e := sum_comm_inner f
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]

lemma sum_comm_234 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
        = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := sum_comm_34 f
    _ = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]

lemma pd3_const (a : Fin 3) (c : ℝ) (x : Coords3) : pd3 a (fun _ => c) x = 0 := by
  simp [pd3]

lemma pd3_add (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y + g y) x = pd3 a f x + pd3 a g x := by
  have hfun : (fun y => f y + g y) = f + g := rfl
  simp only [hfun, pd3, fderiv_add hf hg, add_apply]

lemma pd3_sum_finset {ι : Type*} {s : Finset ι} (a : Fin 3) (F : ι → Coords3 → ℝ) (x : Coords3)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd3 a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd3 a (F i) x := by
  have hfun : (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, F i := by
    funext y
    simp
  rw [hfun, pd3, fderiv_sum hF]
  simp [pd3]

lemma pd3_inducedMetric (c a b : Fin 3) (g : MetricField) (ι : Coords3 → Coords)
    (x : Coords3) (hι : DifferentiableAt ℝ ι x)
    (hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x))
    (hj : ∀ A : Fin 4, ∀ a : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A a) x) :
    pd3 c (fun y => inducedMetric g ι y a b) x =
      ∑ A : Fin 4, ∑ B : Fin 4,
        (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c) *
          jac34 ι x A a * jac34 ι x B b
      + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
            + jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x) := by
  have hcomp : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hι
  have hterm : ∀ A B : Fin 4,
      DifferentiableAt ℝ (fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x :=
    fun A B => ((hcomp A B).mul (hj A a)).mul (hj B b)
  have hsum : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x := by
    intro A
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) (fun B _ => hterm A B)
    have hfun : (fun y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
        = ∑ B : Fin 4, fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b := by
      funext y
      simp
    rw [hfun]
    exact h
  simp only [inducedMetric, Matrix.of_apply]
  rw [pd3_sum_finset (a := c) (F := fun A y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun A _ => hsum A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := c) (F := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun B _ => hterm A B)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * jac34 ι y A a) (g := fun y => jac34 ι y B b)
    (hf := (hcomp A B).mul (hj A a)) (hg := hj B b)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => jac34 ι y A a)
    (hf := hcomp A B) (hg := hj A a)]
  rw [pd3_comp (φ := fun z => g z A B) (ι := ι) (hφ := hg A B) (hι := hι)]
  ring

lemma pd_congr {a : Fin 4} {f f' : Coords → ℝ} {x : Coords} (h : f =ᶠ[𝓝 x] f') :
    pd a f x = pd a f' x := by
  simp only [pd]
  rw [h.fderiv_eq]

lemma christoffel_symm_spacetime {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b c : Fin 4) : christoffel g a b c x = christoffel g a c b x := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have e : ∀ p q : Fin 4, (fun y => g y p q) =ᶠ[𝓝 x] (fun y => g y q p) :=
    fun p q => Filter.eventually_of_mem hU fun y hy => metric_symm hs hy p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr (a := b) (e d c), pd_congr (a := c) (e b d), pd_congr (a := d) (e b c)]
  ring

lemma secondFundForm_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) :
    secondFundForm g ι n x a b = secondFundForm g ι n x b a := by
  have hS : ∀ A : Fin 4,
      (∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g A C D (ι x) * jac34 ι x C a * jac34 ι x D b)
        = ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g A C D (ι x) * jac34 ι x C b * jac34 ι x D a := by
    intro A
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
    rw [christoffel_symm_spacetime hs hx A D C]
    ring
  simp only [secondFundForm, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_jac34_comm a b ι A x hι, hS A]

lemma inducedMetric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (a b : Fin 3) :
    inducedMetric g ι x a b = inducedMetric g ι x b a := by
  simp only [inducedMetric, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring



variable {G : Matrix (Fin 4) (Fin 4) ℝ} {J : Matrix (Fin 4) (Fin 3) ℝ} {n : Fin 4 → ℝ}
  {h : Matrix (Fin 3) (Fin 3) ℝ}

lemma minkowskiMatrix_det_ne_zero : minkowskiMatrix.det ≠ 0 := by
  rw [minkowskiMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  rintro i -
  by_cases h : i = 0 <;> simp [h]

noncomputable def frameMap (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) :
    ((Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := Matrix.mulVec J x.1 + x.2 • n
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]
    abel
  map_smul' c x := by
    simp [Matrix.mulVec_smul, smul_add, smul_smul]

lemma frameMap_apply (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) (c : Fin 3 → ℝ) (β : ℝ) :
    frameMap J n (c, β) = Matrix.mulVec J c + β • n := rfl

lemma dotProduct_normal_jac (hsym : Matrix.transpose G = G)
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0) (c : Fin 3 → ℝ) :
    dotProduct n (Matrix.mulVec G (Matrix.mulVec J c)) = 0 := by
  rw [Matrix.dotProduct_mulVec]
  have h1 : Matrix.vecMul n G = Matrix.mulVec G n := by
    rw [← Matrix.mulVec_transpose, hsym]
  rw [h1, Matrix.dotProduct_mulVec]
  have h2 : Matrix.vecMul (Matrix.mulVec G n) J
      = Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G n) := by
    rw [Matrix.mulVec_transpose]
  rw [h2, Matrix.mulVec_mulVec, hnorm]
  simp

lemma frameMap_injective (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1) :
    Function.Injective (frameMap J n) := by
  rintro ⟨c, β⟩ ⟨c', β'⟩ hcc
  have h0 : frameMap J n ((c, β) - (c', β')) = 0 := by
    rw [map_sub, hcc, sub_self]
  rw [frameMap_apply, Prod.fst_sub, Prod.snd_sub] at h0
  have hkey : dotProduct n (Matrix.mulVec G (Matrix.mulVec J (c - c')))
      + (β - β') * dotProduct n (Matrix.mulVec G n) = 0 := by
    have hc := congrArg (fun v => dotProduct n (Matrix.mulVec G v)) h0
    rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hc
    simpa [smul_eq_mul] using hc
  rw [dotProduct_normal_jac hsym hnorm (c - c'), hunit] at hkey
  have hβ : β = β' := by linarith
  have hc : c = c' := by
    have hz : Matrix.mulVec J (c - c') = 0 := by
      have hzero : Matrix.mulVec J (c - c') + (β - β') • n = 0 := h0
      rw [sub_eq_zero.2 hβ, zero_smul, add_zero] at hzero
      exact hzero
    have h2 : Matrix.mulVec J (c - c') = Matrix.mulVec J 0 := by simp [hz]
    exact sub_eq_zero.1 (hJ h2)
  rw [hc, hβ]

lemma frame_span (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1) (v : Fin 4 → ℝ) :
    ∃ (c : Fin 3 → ℝ) (β : ℝ), v = Matrix.mulVec J c + β • n := by
  have hinj := frameMap_injective hsym hJ hnorm hunit
  have hfr : Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) = Module.finrank ℝ (Fin 4 → ℝ) := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective (frameMap J n) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
  obtain ⟨⟨c, β⟩, hc⟩ := hsurj v
  exact ⟨c, β, by rw [← hc, frameMap_apply]⟩

lemma mulVec_eq_zero_of_induced (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) {w : Fin 3 → ℝ} (hw : Matrix.mulVec h w = 0) :
    w = 0 := by
  have hGinj : Function.Injective (Matrix.mulVec G) :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det G).2 hG)
  have hy : Matrix.mulVec G (Matrix.mulVec J w) = 0 := by
    have hself : dotProduct (Matrix.mulVec G (Matrix.mulVec J w))
        (Matrix.mulVec G (Matrix.mulVec J w)) = 0 := by
      obtain ⟨c, β, hvc⟩ := frame_span hsym hJ hnorm hunit
        (Matrix.mulVec G (Matrix.mulVec J w))
      have h1 : dotProduct (Matrix.mulVec J c)
          (Matrix.mulVec G (Matrix.mulVec J w)) = 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
        have hJt : Matrix.vecMul (Matrix.mulVec G (Matrix.mulVec J w)) J
            = Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G (Matrix.mulVec J w)) := by
          rw [Matrix.mulVec_transpose]
        rw [hJt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hh, hw]
        simp
      have h2 : dotProduct n (Matrix.mulVec G (Matrix.mulVec J w)) = 0 :=
        dotProduct_normal_jac hsym hnorm w
      have h1' : dotProduct (Matrix.mulVec J c) (Matrix.mulVec J c + β • n) = 0 := by
        rw [← hvc]
        exact h1
      have h2' : dotProduct n (Matrix.mulVec J c + β • n) = 0 := by
        rw [← hvc]
        exact h2
      rw [hvc, add_dotProduct, smul_dotProduct, h1', h2']
      simp
    exact dotProduct_self_eq_zero.1 hself
  have hJw : Matrix.mulVec J w = 0 := hGinj (by rw [hy, Matrix.mulVec_zero])
  exact hJ (by rw [hJw, Matrix.mulVec_zero])

lemma inducedMetric_isUnit_det (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) : IsUnit h.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : Matrix.mulVec h (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.1 (mulVec_eq_zero_of_induced hG hsym hJ hnorm hunit hh h0)

theorem inverse_eq_frame_decomposition (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) (hhG : IsUnit h.det) :
    G⁻¹ = J * h⁻¹ * Matrix.transpose J - Matrix.vecMulVec n n := by
  set X := J * h⁻¹ * Matrix.transpose J - Matrix.vecMulVec n n with hX
  have hXJ : ∀ c : Fin 3 → ℝ, Matrix.mulVec X (Matrix.mulVec G (Matrix.mulVec J c))
      = Matrix.mulVec J c := by
    intro c
    rw [hX, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    have hJt : Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G (Matrix.mulVec J c))
        = Matrix.mulVec h c := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hh]
    have hhinv : Matrix.mulVec h⁻¹ (Matrix.mulVec h c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul h hhG, Matrix.one_mulVec]
    rw [hJt, hhinv, dotProduct_normal_jac hsym hnorm c]
    simp
  have hXn : Matrix.mulVec X (Matrix.mulVec G n) = n := by
    rw [hX, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    have hJt : Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G n) = 0 := by
      rw [Matrix.mulVec_mulVec, hnorm]
    rw [hJt, hunit]
    simp
  have hleft : X * G = 1 := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    obtain ⟨c, β, hvc⟩ := frame_span hsym hJ hnorm hunit v
    rw [hvc, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hXJ c, hXn, Matrix.one_mulVec]
  exact Matrix.inv_eq_left_inv hleft




variable {U : Set Coords} {g : MetricField}

lemma gip_eq_dotProduct (g : MetricField) (x : Coords) (u v : Coords) :
    gip g x u v = dotProduct u (Matrix.mulVec (g x) v) := by
  simp only [gip, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

lemma inducedMetric_eq_mul (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) :
    inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x := by
  ext a b
  simp only [inducedMetric, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [mul_assoc, mul_comm]

lemma mulVec_transpose_mul_eq_zero {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0) :
    Matrix.mulVec (Matrix.transpose (jac34 ι x) * g (ι x)) (n x) = 0 := by
  funext b
  show Matrix.mulVec (Matrix.transpose (jac34 ι x) * g (ι x)) (n x) b = 0
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← hnorm b]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [metric_symm hs hx i k]
  ring

theorem ginv_eq_inducedMetric_sub {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    ginv g (ι x) = jac34 ι x * (inducedMetric g ι x)⁻¹ * Matrix.transpose (jac34 ι x)
      - Matrix.vecMulVec (n x) (n x) := by
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  have hh : inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x :=
    inducedMetric_eq_mul g ι x
  have hhG : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' hh
  exact inverse_eq_frame_decomposition hsym hJ hnorm' hunit' hh hhG




variable {U : Set Coords} {g : MetricField}

lemma ginv_symm_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d e : Fin 4) :
    ginv g x d e = ginv g x e d := by
  have hsym : Matrix.transpose (g x) = g x := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have ht : Matrix.transpose (ginv g x) = ginv g x := by
    rw [ginv, Matrix.transpose_nonsing_inv, hsym]
  have hde := congrFun (congrFun ht d) e
  simpa [Matrix.transpose_apply] using hde.symm

lemma sum_ginv_mul_metric_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have hG : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have h := Matrix.nonsing_inv_mul (g x) hG
  have hdc := congrFun (congrFun h d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_christoffel_mul_metric_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := by
    intro d
    rw [← sum_ginv_mul_metric_spacetime hs hx d c]
    exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm_spacetime hs hx e d]
  calc ∑ e : Fin 4, christoffel g e a b x * g x e c
      = ∑ e : Fin 4, ∑ d : Fin 4, ((1 / 2 : ℝ) * ginv g x e d *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x)) * g x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ d : Fin 4, ginv g x e d * g x e c *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c) *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
        simp only [hsum]
        simp

lemma pd_metric_eq_christoffel_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    refine pd_congr ?_
    filter_upwards [hs.isOpen.mem_nhds hx] with z hz
    exact metric_symm hs hz c b
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b := by
    exact Finset.sum_congr rfl fun e _ => by rw [metric_symm hs hx b e]
  rw [sum_christoffel_mul_metric_spacetime hs hx a b c, h2, sum_christoffel_mul_metric_spacetime hs hx a c b,
    hbc]
  ring

lemma pd3_metric_eq_christoffel_spacetime (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by
  have hdiff : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  rw [pd3_comp (φ := fun z => g z a b) (ι := ι) (hφ := hdiff a b) (hι := hι)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd_metric_eq_christoffel_spacetime hs hx E a b]




variable {U : Set Coords} {g : MetricField}

lemma jac34_differentiableAt {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 2 ι x)
    (A : Fin 4) (a : Fin 3) : DifferentiableAt ℝ (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z : Coords3 => ι z A)) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have happ : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun z : Coords3 => ι z A) y (dir3 a)) x :=
    hd.clm_apply (differentiableAt_const (dir3 a))
  simpa [jac34, pd3] using happ

/-- A chart derivative is differentiable where the function is twice continuously
differentiable. -/
lemma pd3_differentiableAt_of_contDiffAt {f : Coords3 → ℝ} {x : Coords3} (a : Fin 3)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => pd3 a f y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by simp)
  simpa [pd3] using h2.clm_apply (differentiableAt_const (dir3 a))

/-- The slice Christoffel symbol is differentiable where the metric is entrywise twice
continuously differentiable and its determinant does not vanish at the point.  This is what the
derivative half of the Gauss bridge needs and what its `ContDiffAt 2` hypothesis does not supply
by itself: `∂h` differentiable is second differentiability of the metric. -/
lemma christoffel3_differentiableAt (h : Field3) {x : Coords3} (a b c : Fin 3)
    (hh : ∀ p q : Fin 3, ContDiffAt ℝ 2 (fun y => h y p q) x) (hdet : (h x).det ≠ 0) :
    DifferentiableAt ℝ (christoffel3 h a b c) x := by
  have hgD : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => h y p q) x :=
    fun p q => (hh p q).differentiableAt (by simp)
  have hpd : ∀ (e p q : Fin 3), DifferentiableAt ℝ (fun y => pd3 e (fun z => h z p q) y) x :=
    fun e p q => pd3_differentiableAt_of_contDiffAt e (hh p q)
  have hT : ∀ d : Fin 3, DifferentiableAt ℝ
      (fun y => pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y) x :=
    fun d => ((hpd b d c).add (hpd c b d)).sub (hpd d b c)
  have hterm : ∀ d : Fin 3, DifferentiableAt ℝ
      (fun y => ginv3 h y a d * (pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y)) x :=
    fun d => (ginv3_differentiableAt h hgD hdet a d).mul (hT d)
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y)) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun d y => ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y)) (fun d _ => hterm d)
    have hfun : (fun y : Coords3 => ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y))
        = ∑ d : Fin 3, fun y => ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y) := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : christoffel3 h a b c = fun y => (1 / 2 : ℝ) *
      ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y) := rfl
  rw [hshow]
  exact hsum.const_mul (1 / 2 : ℝ)

/-- A Jacobian column is twice continuously differentiable where the immersion is three times
continuously differentiable. -/
lemma jac34_contDiffAt {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 3 ι x)
    (A : Fin 4) (a : Fin 3) : ContDiffAt ℝ 2 (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 3 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 3 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    simpa [Function.comp_def] using hproj.contDiffAt.comp x hι
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ (fun z : Coords3 => ι z A)) x :=
    hf.fderiv_right (m := 2) (by norm_num)
  simpa [jac34, pd3] using h1.clm_apply contDiffAt_const

/-- The induced metric of a slice is twice continuously differentiable where the immersion is
three times continuously differentiable and the ambient metric is smooth.  This is the `C²`
regularity of `h` that `christoffel3_differentiableAt` consumes, and the reason the Gauss target
is published at `ContDiffAt 3` rather than at `ContDiffAt 2`. -/
lemma inducedMetric_contDiffAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (a b : Fin 3) : ContDiffAt ℝ 2 (fun y => inducedMetric g ι y a b) x := by
  have hg : ∀ A B : Fin 4, ContDiffAt ℝ 2 (fun z => g z A B) (ι x) :=
    fun A B => ((hs.smooth A B).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by simp)
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hcomp : ∀ A B : Fin 4, ContDiffAt ℝ 2 (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hι2
  have hj : ∀ (A : Fin 4) (c : Fin 3), ContDiffAt ℝ 2 (fun y => jac34 ι y A c) x :=
    fun A c => jac34_contDiffAt hι A c
  have hterm : ∀ A B : Fin 4, ContDiffAt ℝ 2
      (fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x :=
    fun A B => ((hcomp A B).mul (hj A a)).mul (hj B b)
  simp only [inducedMetric, Matrix.of_apply]
  exact ContDiffAt.sum (fun A _ => ContDiffAt.sum (fun B _ => hterm A B))

/-- The slice Christoffel symbols of a `C³` slice are differentiable at every point where the
induced metric is invertible.  This is exactly the hypothesis `pd3_christoffel3` takes, so the
`∂Γ` expansion of the Gauss identity is now available at the target's own regularity. -/
lemma christoffel3_inducedMetric_differentiableAt {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hdet : (inducedMetric g ι x).det ≠ 0) (a b c : Fin 3) :
    DifferentiableAt ℝ (christoffel3 (inducedMetric g ι) a b c) x :=
  christoffel3_differentiableAt (h := inducedMetric g ι) (x := x) a b c
    (fun p q => inducedMetric_contDiffAt hs hx hι p q) hdet

/-- A chart derivative along a four-dimensional coordinate direction is differentiable where the
function is twice continuously differentiable. -/
lemma pd_differentiableAt_of_contDiffAt {f : Coords → ℝ} {x : Coords} (a : Fin 4)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => pd a f y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by simp)
  simpa [pd] using h2.clm_apply (differentiableAt_const (dir a))

/-- A component of the inverse metric is differentiable where the metric is entrywise
differentiable and its determinant does not vanish at the point. -/
lemma ginv_differentiableAt (g : MetricField) {x : Coords}
    (hg : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x) (hdet : (g x).det ≠ 0)
    (a b : Fin 4) : DifferentiableAt ℝ (fun y => ginv g y a b) x := by
  simpa [ginv] using DifferentiableAt.matrix_inv (M := g) hg hdet a b

/-- The chart Christoffel symbol is differentiable where the metric is entrywise twice
continuously differentiable and its determinant does not vanish. -/
lemma christoffel_differentiableAt (g : MetricField) {x : Coords}
    (hh : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g z a b) x) (hdet : (g x).det ≠ 0)
    (a b c : Fin 4) : DifferentiableAt ℝ (christoffel g a b c) x := by
  have hgD : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x :=
    fun p q => (hh p q).differentiableAt (by simp)
  have hpd : ∀ (e p q : Fin 4), DifferentiableAt ℝ (fun y => pd e (fun z => g z p q) y) x :=
    fun e p q => pd_differentiableAt_of_contDiffAt e (hh p q)
  have hT : ∀ d : Fin 4, DifferentiableAt ℝ
      (fun y => pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y) x :=
    fun d => ((hpd b d c).add (hpd c b d)).sub (hpd d b c)
  have hterm : ∀ d : Fin 4, DifferentiableAt ℝ
      (fun y => ginv g y a d * (pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y)) x :=
    fun d => (ginv_differentiableAt g hgD hdet a d).mul (hT d)
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y)) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun d y => ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y)) (fun d _ => hterm d)
    have hfun : (fun y : Coords => ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y))
        = ∑ d : Fin 4, fun y => ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y) := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : christoffel g a b c = fun y => (1 / 2 : ℝ) *
      ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y) := rfl
  rw [hshow]
  exact hsum.const_mul (1 / 2 : ℝ)

/-- The chart Christoffel symbol composed with the immersion is differentiable where the immersion
is differentiable, the metric is smooth on the spacetime and the metric at the point is invertible. -/
lemma christoffel_comp_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x)
    (hdet : (g (ι x)).det ≠ 0) (a b c : Fin 4) :
    DifferentiableAt ℝ (fun y => christoffel g a b c (ι y)) x :=
  (christoffel_differentiableAt g
    (fun p q => ((hs.smooth p q).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by simp))
    hdet a b c).comp x hι

/-- The covariant derivative of a Jacobian column along the slice is differentiable where the
immersion is `C³`, the metric is smooth on the spacetime and its value at the point is invertible. -/
lemma connD_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a b : Fin 3) (A : Fin 4) :
    DifferentiableAt ℝ (fun y => connD g ι a b A y) x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hjac : ∀ (C : Fin 4) (c : Fin 3), DifferentiableAt ℝ (fun y => jac34 ι y C c) x :=
    fun C c => jac34_differentiableAt hι2 C c
  have hpd3 : DifferentiableAt ℝ (fun y => pd3 a (fun z => jac34 ι z A b) y) x :=
    pd3_differentiableAt_of_contDiffAt a (jac34_contDiffAt hι A b)
  have hG : ∀ C D : Fin 4, DifferentiableAt ℝ (fun y => christoffel g A C D (ι y)) x :=
    fun C D => christoffel_comp_differentiableAt hs hx (hι2.differentiableAt (by norm_num)) hdet A C D
  have hterm : ∀ C D : Fin 4, DifferentiableAt ℝ
      (fun y => christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) x :=
    fun C D => ((hG C D).mul (hjac C a)).mul (hjac D b)
  have houter : DifferentiableAt ℝ
      (fun y => ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun C y => ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) (fun C _ => by
        have hinner := DifferentiableAt.sum (u := Finset.univ)
          (A := fun D y => christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
          (fun D _ => hterm C D)
        have hfun : (fun y : Coords3 => ∑ D : Fin 4,
            christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
            = ∑ D : Fin 4, fun y =>
              christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := by
          funext y
          simp
        rw [hfun]
        exact hinner)
    have hfun : (fun y : Coords3 => ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
        = ∑ C : Fin 4, fun y => ∑ D : Fin 4,
          christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : connD g ι a b A = fun y => pd3 a (fun z => jac34 ι z A b) y
      + ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := rfl
  rw [hshow]
  exact hpd3.add houter

/-- The second fundamental form is differentiable where the immersion is `C³`, the metric is smooth
on the spacetime, its value at the point is invertible and the normal field is differentiable. -/
lemma secondFundForm_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x)
    (hdet : (g (ι x)).det ≠ 0) (a b : Fin 3) :
    DifferentiableAt ℝ (fun y => secondFundForm g ι n y a b) x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hg0 : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) :=
    fun A B => ((hs.smooth A B).differentiableOn (by simp)).differentiableAt
      (hs.isOpen.mem_nhds hx)
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg0 A B).comp x (hι2.differentiableAt (by norm_num))
  have hconn : ∀ A : Fin 4, DifferentiableAt ℝ (fun y => connD g ι a b A y) x :=
    fun A => connD_differentiableAt hs hx hι hdet a b A
  have hterm : ∀ A B : Fin 4, DifferentiableAt ℝ
      (fun y => g (ι y) A B * connD g ι a b A y * n y B) x :=
    fun A B => ((hg A B).mul (hconn A)).mul (hn B)
  have houter : DifferentiableAt ℝ
      (fun y => ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * connD g ι a b A y * n y B) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun A y => ∑ B : Fin 4, g (ι y) A B * connD g ι a b A y * n y B) (fun A _ => by
        have hinner := DifferentiableAt.sum (u := Finset.univ)
          (A := fun B y => g (ι y) A B * connD g ι a b A y * n y B)
          (fun B _ => hterm A B)
        have hfun : (fun y : Coords3 => ∑ B : Fin 4, g (ι y) A B * connD g ι a b A y * n y B)
            = ∑ B : Fin 4, fun y => g (ι y) A B * connD g ι a b A y * n y B := by
          funext y
          simp
        rw [hfun]
        exact hinner)
    have hfun : (fun y : Coords3 => ∑ A : Fin 4, ∑ B : Fin 4,
        g (ι y) A B * connD g ι a b A y * n y B)
        = ∑ A : Fin 4, fun y => ∑ B : Fin 4,
          g (ι y) A B * connD g ι a b A y * n y B := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : (fun y => secondFundForm g ι n y a b)
      = fun y => -∑ A : Fin 4, ∑ B : Fin 4,
        g (ι y) A B * connD g ι a b A y * n y B := rfl
  rw [hshow]
  exact houter.neg

noncomputable def Wmat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun F A => ∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c

lemma pd3_metric_matrix (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3}
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (c : Fin 3) :
    Matrix.of (fun A B => pd3 c (fun y => g (ι y) A B) x)
      = Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x := by
  ext A B
  simp only [Matrix.of_apply]
  rw [pd3_metric_eq_christoffel_spacetime hs ι x hx hι A B c]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Wmat, Matrix.of_apply]
  have hL : (∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
        + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F) * jac34 ι x E c)
      = (∑ E : Fin 4, ∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B * jac34 ι x E c)
        + ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E B (ι x) * g (ι x) A F * jac34 ι x E c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hL]
  have h1 : (∑ E : Fin 4, ∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B * jac34 ι x E c)
      = ∑ F : Fin 4, (∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c) * g (ι x) F B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun E _ => by ring
  have h2 : (∑ E : Fin 4, ∑ F : Fin 4,
          christoffel g F E B (ι x) * g (ι x) A F * jac34 ι x E c)
      = ∑ F : Fin 4, g (ι x) A F * ∑ E : Fin 4, christoffel g F E B (ι x) * jac34 ι x E c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => by ring
  rw [h1, h2]

lemma connD_unfold (g : MetricField) (ι : Coords3 → Coords) (c a : Fin 3) (A : Fin 4)
    (x : Coords3) :
    connD g ι c a A x
      = pd3 c (fun y => jac34 ι y A a) x + (Wmat g ι c x * jac34 ι x) A a := by
  have h2 : (Wmat g ι c x * jac34 ι x) A a
      = ∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g A C D (ι x) * jac34 ι x C c * jac34 ι x D a := by
    simp only [Wmat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [connD, ← h2]

lemma sum_mul_jac34 (ι : Coords3 → Coords) (x : Coords3) (Y : Matrix (Fin 4) (Fin 4) ℝ)
    (a b : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, Y A B * jac34 ι x A a * jac34 ι x B b
      = (Matrix.transpose (jac34 ι x) * Y * jac34 ι x) a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma sum_connD_first (ι : Coords3 → Coords) (x : Coords3)
    (W G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (Matrix.transpose (W * jac34 ι x) * G * jac34 ι x) a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * (W * jac34 ι x) A a * jac34 ι x B b := by
  have hL : (Matrix.transpose (W * jac34 ι x) * G * jac34 ι x) a b
      = ∑ B : Fin 4, ∑ A : Fin 4, (W * jac34 ι x) A a * G A B * jac34 ι x B b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Matrix.transpose_apply]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma sum_connD_second (ι : Coords3 → Coords) (x : Coords3)
    (W G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (Matrix.transpose (jac34 ι x) * G * (W * jac34 ι x)) a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * jac34 ι x A a * (W * jac34 ι x) B b := by
  have hL : (Matrix.transpose (jac34 ι x) * G * (W * jac34 ι x)) a b
      = ∑ B : Fin 4, ∑ A : Fin 4, jac34 ι x A a * G A B * (W * jac34 ι x) B b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Matrix.transpose_apply]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma pd3_inducedMetric_eq_connD (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (c a b : Fin 3) :
    pd3 c (fun y => inducedMetric g ι y a b) x
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (connD g ι c a A x * jac34 ι x B b + jac34 ι x A a * connD g ι c b B x) := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by simp)
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  have hj : ∀ A : Fin 4, ∀ a : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A a) x :=
    fun A A' => jac34_differentiableAt hι A A'
  rw [pd3_inducedMetric c a b g ι x hιd hg hj]
  have hcomp : ∀ A B : Fin 4, (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c)
      = pd3 c (fun y => g (ι y) A B) x := fun A B =>
    (pd3_comp c (fun z => g z A B) ι x (hg A B) hιd).symm
  have hM : ∀ A B : Fin 4, pd3 c (fun y => g (ι y) A B) x
      = (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) A B := by
    intro A B
    have h := congrFun (congrFun (pd3_metric_matrix hs hx hιd c) A) B
    simpa [Matrix.of_apply] using h
  have hS1 : (∑ A : Fin 4, ∑ B : Fin 4,
        (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c) *
          jac34 ι x A a * jac34 ι x B b)
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * (Wmat g ι c x * jac34 ι x) A a * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * jac34 ι x A a * (Wmat g ι c x * jac34 ι x) B b := by
    simp only [hcomp, hM]
    rw [sum_mul_jac34 ι x
      (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) a b]
    have hmat : Matrix.transpose (jac34 ι x) *
        (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) *
          jac34 ι x
        = Matrix.transpose (Wmat g ι c x * jac34 ι x) * g (ι x) * jac34 ι x
          + Matrix.transpose (jac34 ι x) * g (ι x) * (Wmat g ι c x * jac34 ι x) := by
      rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.add_apply, sum_connD_first ι x (Wmat g ι c x) (g (ι x)) a b,
      sum_connD_second ι x (Wmat g ι c x) (g (ι x)) a b]
  have hS2 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
          + jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x))
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  have hT : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (connD g ι c a A x * jac34 ι x B b + jac34 ι x A a * connD g ι c b B x))
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * (Wmat g ι c x * jac34 ι x) A a * jac34 ι x B b
          + ∑ A : Fin 4, ∑ B : Fin 4,
              g (ι x) A B * jac34 ι x A a * (Wmat g ι c x * jac34 ι x) B b)
        + (∑ A : Fin 4, ∑ B : Fin 4,
              g (ι x) A B * pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
            + ∑ A : Fin 4, ∑ B : Fin 4,
                g (ι x) A B * jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x) := by
    simp only [connD_unfold, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  rw [hS1, hS2, ← hT]

/-- The chart derivative of a slice Christoffel symbol, by the product rule: the derivative of the
inverse metric times the three metric derivatives, plus the inverse metric times the derivative of
those three, with the second derivative of the metric left unevaluated.  This is the expansion the
derivative half of the Gauss bridge consumes.  It needs the slice Christoffel symbols to be
differentiable at `x`, which the identity's own hypotheses do not supply: `ContDiffAt 2` of the
immersion makes the induced metric `C¹` only, so `∂h` can have a kink at `x`, and then both `pd3`
terms of `riemann3` are Lean's junk value `0` (see `scripts/checks/check_gauss_lowered_c3.py`). -/
lemma pd3_christoffel3 (h : Field3) (x : Coords3) (a d b c : Fin 3)
    (hgi : ∀ e : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a e) x)
    (hT : ∀ e : Fin 3, DifferentiableAt ℝ (fun y =>
      pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y) x) :
    pd3 c (christoffel3 h a d b) x
      = (1 / 2 : ℝ) * ∑ e : Fin 3,
          (pd3 c (fun y => ginv3 h y a e) x *
              (pd3 d (fun z => h z e b) x + pd3 b (fun z => h z d e) x
                - pd3 e (fun z => h z d b) x)
            + ginv3 h x a e *
              pd3 c (fun y => pd3 d (fun z => h z e b) y
                + pd3 b (fun z => h z d e) y - pd3 e (fun z => h z d b) y) x) := by
  have hT' : ∀ e : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x :=
    fun e => (hgi e).mul (hT e)
  have hsum : DifferentiableAt ℝ (fun y => ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x := by
    have hAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun e y => ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (fun e _ => hT' e)
    have hfun : (fun y : Coords3 => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y))
        = ∑ e : Fin 3, fun y => ginv3 h y a e *
          (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
            - pd3 e (fun z => h z d b) y) := by
      funext y
      simp
    rw [hfun]
    exact hAll
  have hchain : pd3 c (fun y => (1 / 2 : ℝ) * ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x
      = (1 / 2 : ℝ) * pd3 c (fun y => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) x := by
    rw [pd3_mul (f := fun _ : Coords3 => (1 / 2 : ℝ))
      (g := fun y => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (hf := differentiableAt_const _) (hg := hsum)]
    have hc : pd3 c (fun _ : Coords3 => (1 / 2 : ℝ)) x = 0 := by
      simpa using pd3_const (a := c) (c := (1 / 2 : ℝ)) (x := x)
    rw [hc, zero_mul, zero_add]
  have hstep : pd3 c (fun y => ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x
      = ∑ e : Fin 3,
          (pd3 c (fun y => ginv3 h y a e) x *
              (pd3 d (fun z => h z e b) x + pd3 b (fun z => h z d e) x
                - pd3 e (fun z => h z d b) x)
            + ginv3 h x a e *
              pd3 c (fun y => pd3 d (fun z => h z e b) y
                + pd3 b (fun z => h z d e) y - pd3 e (fun z => h z d b) y) x) := by
    rw [pd3_sum_finset (a := c)
      (F := fun e y => ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (x := x) (hF := fun e _ => hT' e)]
    exact Finset.sum_congr rfl fun e _ => pd3_mul c _ _ x (hgi e) (hT e)
  have hdef : christoffel3 h a d b = fun y => (1 / 2 : ℝ) * ∑ e : Fin 3,
      ginv3 h y a e * (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y) := rfl
  rw [hdef, hchain, hstep]

lemma connD_symm_spacetime (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by
  simp only [connD]
  rw [pd3_jac34_comm a b ι A x hι]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [christoffel_symm_spacetime hs hx A D C]
  ring

lemma sum_metric_swap (hs : IsSpacetime U g) (ι : Coords3 → Coords) {x : Coords3}
    (hx : ι x ∈ U) (f j : Fin 4 → ℝ) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (f A * j B)
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (j A * f B) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring

lemma gauss_secondFundForm (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (a b d : Fin 3) :
    2 * ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = pd3 a (fun y => inducedMetric g ι y b d) x
        + pd3 b (fun y => inducedMetric g ι y a d) x
        - pd3 d (fun y => inducedMetric g ι y a b) x := by
  rw [pd3_inducedMetric_eq_connD hs ι x hx hι a b d,
    pd3_inducedMetric_eq_connD hs ι x hx hι b a d,
    pd3_inducedMetric_eq_connD hs ι x hx hι d a b]
  have hs1 : ∀ A : Fin 4, connD g ι b a A x = connD g ι a b A x :=
    fun A => connD_symm_spacetime hs hx hι b a A
  have hs2 : ∀ A : Fin 4, connD g ι d a A x = connD g ι a d A x :=
    fun A => connD_symm_spacetime hs hx hι d a A
  have hs3 : ∀ A : Fin 4, connD g ι d b A x = connD g ι b d A x :=
    fun A => connD_symm_spacetime hs hx hι d b A
  simp only [hs1, hs2, hs3, mul_add, Finset.sum_add_distrib]
  rw [sum_metric_swap hs ι hx (fun A => connD g ι a d A x) (fun B => jac34 ι x B b)]
  ring

lemma pd3_congr {a : Fin 3} {f f' : Coords3 → ℝ} {x : Coords3} (h : f =ᶠ[𝓝 x] f') :
    pd3 a f x = pd3 a f' x := by
  simp only [pd3]
  rw [h.fderiv_eq]

lemma inducedMetric_isUnit_det_slice {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    IsUnit (inducedMetric g ι x).det := by
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  exact inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' (inducedMetric_eq_mul g ι x)

lemma sum_ginv3_mul_inducedMetric {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (d e : Fin 3) :
    ∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c
      = if d = e then 1 else 0 := by
  have hh : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  have h := Matrix.mul_nonsing_inv (inducedMetric g ι x) hh
  have hde := congrFun (congrFun h d) e
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hde

lemma christoffel3_contract {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x d c
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
  have h1 : ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x d c
      = (1 / 2 : ℝ) * ∑ c : Fin 3, (∑ e : Fin 3, ginv3 (inducedMetric g ι) x c e *
            (pd3 a (fun y => inducedMetric g ι y e b) x
              + pd3 b (fun y => inducedMetric g ι y a e) x
              - pd3 e (fun y => inducedMetric g ι y a b) x)) *
          inducedMetric g ι x d c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [christoffel3]
    ring
  have h2 : (1 / 2 : ℝ) * ∑ c : Fin 3, (∑ e : Fin 3, ginv3 (inducedMetric g ι) x c e *
          (pd3 a (fun y => inducedMetric g ι y e b) x
            + pd3 b (fun y => inducedMetric g ι y a e) x
            - pd3 e (fun y => inducedMetric g ι y a b) x)) *
        inducedMetric g ι x d c
      = (1 / 2 : ℝ) * ∑ e : Fin 3,
          (∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) *
            (pd3 a (fun y => inducedMetric g ι y e b) x
              + pd3 b (fun y => inducedMetric g ι y a e) x
              - pd3 e (fun y => inducedMetric g ι y a b) x) := by
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
  have h3 : (1 / 2 : ℝ) * ∑ e : Fin 3,
        (∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) *
          (pd3 a (fun y => inducedMetric g ι y e b) x
            + pd3 b (fun y => inducedMetric g ι y a e) x
            - pd3 e (fun y => inducedMetric g ι y a b) x)
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
    have hdelta : ∀ e : Fin 3, (∑ c : Fin 3,
        ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) = if d = e then 1 else 0 :=
      fun e => sum_ginv3_mul_inducedMetric hs ι n x hx himm hnorm hunit d e
    simp only [hdelta]
    congr 1
    simp [Finset.sum_ite_eq]
  exact h1.trans (h2.trans h3)

theorem gauss_relation {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d := by
  have h2 := gauss_secondFundForm hs ι x hx hι a b d
  have hcc := christoffel3_contract hs ι n x hx himm hnorm hunit a b d
  have hsym1 : ∀ c : Fin 3, inducedMetric g ι x c d = inducedMetric g ι x d c :=
    fun c => inducedMetric_symm hs ι x hx c d
  have hR : (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d)
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
    rw [← hcc]
    exact Finset.sum_congr rfl fun c _ => by rw [hsym1 c]
  have hsym2 : pd3 a (fun y => inducedMetric g ι y b d) x
      = pd3 a (fun y => inducedMetric g ι y d b) x := by
    refine pd3_congr ?_
    have hcont : ContinuousAt ι x := ContDiffAt.continuousAt hι
    filter_upwards [hcont.eventually_mem (hs.isOpen.mem_nhds hx)] with y hy
    exact inducedMetric_symm hs ι y hy b d
  rw [hR, ← hsym2]
  linarith

lemma vec_eq_frame_sum {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (w : Fin 4 → ℝ) :
    w = Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
          (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) w)))
        - (dotProduct (n x) (Matrix.mulVec (g (ι x)) w)) • n x := by
  have hgdet : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have h4 : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) w) = w := by
    rw [Matrix.mulVec_mulVec, ginv,
      Matrix.nonsing_inv_mul (g (ι x)) hgdet, Matrix.one_mulVec]
  have h3 : ginv g (ι x)
      = jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x)
        - Matrix.vecMulVec (n x) (n x) := by
    simpa [ginv3] using ginv_eq_inducedMetric_sub hs ι n x hx himm hnorm hunit
  have hmain : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) w)
      = Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
            (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) w)))
          - (dotProduct (n x) (Matrix.mulVec (g (ι x)) w)) • n x := by
    rw [h3, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    simp
  rw [← hmain]
  exact h4.symm

lemma gauss_formula {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x
      = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
        + secondFundForm g ι n x a b * n x A := by
  have hgdet : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hhdet : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  set v : Fin 4 → ℝ := fun A => connD g ι a b A x with hv
  set cc : Fin 3 → ℝ := fun c => christoffel3 (inducedMetric g ι) c a b x with hcc
  -- the ambient metric contracted with the normal and the Jacobian columns
  have h1 : Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) v)
      = Matrix.mulVec (inducedMetric g ι x) cc := by
    funext e
    have hgr := gauss_relation hs ι n x hx hι himm hnorm hunit a b e
    have hL : (∑ i : Fin 4, jac34 ι x i e * (∑ j : Fin 4, g (ι x) i j * v j))
        = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (v j * jac34 ι x i e) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [metric_symm hs hx j i]
      ring
    have hR : (∑ i : Fin 3,
          inducedMetric g ι x e i * christoffel3 (inducedMetric g ι) i a b x)
        = ∑ i : Fin 3,
            christoffel3 (inducedMetric g ι) i a b x * inducedMetric g ι x i e := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inducedMetric_symm hs ι x hx e i]
      ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hcc]
    rw [hL, hR, ← hgr]
  -- the induced inverse undoes the induced metric
  have h2 : Matrix.mulVec (ginv3 (inducedMetric g ι) x)
      (Matrix.mulVec (inducedMetric g ι x) cc) = cc := by
    rw [Matrix.mulVec_mulVec, ginv3,
      Matrix.nonsing_inv_mul (inducedMetric g ι x) hhdet, Matrix.one_mulVec]
  -- the explicit inverse of the ambient metric
  have h3 : ginv g (ι x)
      = jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x)
        - Matrix.vecMulVec (n x) (n x) := by
    simpa [ginv3] using ginv_eq_inducedMetric_sub hs ι n x hx himm hnorm hunit
  have h4 : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) v) = v := by
    rw [Matrix.mulVec_mulVec, ginv,
      Matrix.nonsing_inv_mul (g (ι x)) hgdet, Matrix.one_mulVec]
  -- the normal component is minus the second fundamental form
  have hvn : dotProduct (n x) (Matrix.mulVec (g (ι x)) v)
      = - secondFundForm g ι n x a b := by
    rw [secondFundForm_eq_connD, neg_neg]
    have hL : (∑ i : Fin 4, n x i * (∑ j : Fin 4, g (ι x) i j * connD g ι a b j x))
        = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (connD g ι a b j x * n x i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [metric_symm hs hx j i]
      ring
    simp only [dotProduct, Matrix.mulVec, hv]
    rw [hL]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hvec : (Matrix.mulVec (Matrix.vecMulVec (n x) (n x))
        (Matrix.mulVec (g (ι x)) v)) A
      = n x A * (dotProduct (n x) (Matrix.mulVec (g (ι x)) v)) := by
    rw [Matrix.vecMulVec_mulVec]
    simp
  -- the tangential part is the induced connection
  have hJ : (Matrix.mulVec
        (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
        (Matrix.mulVec (g (ι x)) v)) A
      = (Matrix.mulVec (jac34 ι x) cc) A := by
    have e1 : Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
          (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) v)))
        = Matrix.mulVec
          (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
          (Matrix.mulVec (g (ι x)) v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [← e1, h1, h2]
  calc connD g ι a b A x
      = v A := by rw [hv]
    _ = (Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) v)) A := by rw [h4]
    _ = (Matrix.mulVec (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
            (Matrix.mulVec (g (ι x)) v)) A
          - (Matrix.mulVec (Matrix.vecMulVec (n x) (n x))
              (Matrix.mulVec (g (ι x)) v)) A := by
          rw [h3, Matrix.sub_mulVec, Pi.sub_apply]
    _ = (Matrix.mulVec (jac34 ι x) cc) A
          - n x A * (dotProduct (n x) (Matrix.mulVec (g (ι x)) v)) := by
          rw [hJ, hvec]
    _ = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
          + secondFundForm g ι n x a b * n x A := by
          rw [hvn]
          have hsum : (Matrix.mulVec (jac34 ι x) cc) A
              = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c := by
            simp only [Matrix.mulVec, dotProduct, hcc]
            exact Finset.sum_congr rfl fun c _ => by ring
          rw [hsum]
          ring

lemma gip_smul (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x (c • u) v = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma gip_smul_right (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x u (c • v) = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma normal_eq_smul {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n n' : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1)
    (hnorm' : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n' x A * jac34 ι x B b = 0)
    (hunit' : gip g (ι x) (n' x) (n' x) = -1) :
    ∃ c : ℝ, c * c = 1 ∧ n' x = c • n x := by
  -- a second normal has no tangential component
  have horth : Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) (n' x))
      = 0 := by
    funext e
    have hcon : (Matrix.mulVec (Matrix.transpose (jac34 ι x))
          (Matrix.mulVec (g (ι x)) (n' x))) e
        = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n' x A * jac34 ι x B e := by
      have hl : (∑ i : Fin 4, jac34 ι x i e * (∑ j : Fin 4, g (ι x) i j * n' x j))
          = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (n' x j * jac34 ι x i e) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [metric_symm hs hx j i]
        ring
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hl]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hcon]
    simpa using hnorm' e
  have hexp := vec_eq_frame_sum hs ι n x hx himm hnorm hunit (n' x)
  rw [horth] at hexp
  have hz1 : Matrix.mulVec (ginv3 (inducedMetric g ι) x) (0 : Fin 3 → ℝ) = 0 := by simp
  have hz2 : Matrix.mulVec (jac34 ι x) (0 : Fin 3 → ℝ) = 0 := by simp
  rw [hz1, hz2] at hexp
  set c : ℝ := -(dotProduct (n x) (Matrix.mulVec (g (ι x)) (n' x))) with hc
  have hrep : n' x = c • n x := by
    rw [hc]
    simpa using hexp
  refine ⟨c, ?_, hrep⟩
  have hnn : gip g (ι x) (n' x) (n' x) = c * c * gip g (ι x) (n x) (n x) := by
    rw [hrep, gip_smul, gip_smul_right]
    ring
  rw [hunit, hunit'] at hnn
  linarith

noncomputable def frameAug (ι : Coords3 → Coords) (x : Coords3) (v : Coords) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun A B => if h : (B : ℕ) < 3 then jac34 ι x A ⟨B, h⟩ else v A

lemma frameAug_last (ι : Coords3 → Coords) (x : Coords3) (v : Coords) (A : Fin 4) :
    frameAug ι x v A (Fin.last 3) = v A := by
  simp [frameAug]

lemma frameAug_castSucc (ι : Coords3 → Coords) (x : Coords3) (v : Coords)
    (A : Fin 4) (j : Fin 3) :
    frameAug ι x v A (Fin.castSucc j) = jac34 ι x A j := by
  simp [frameAug]

lemma succAbove_last_eq (j : Fin 3) :
    (Fin.last 3 : Fin 4).succAbove j = Fin.castSucc j :=
  Fin.succAbove_of_castSucc_lt _ _ (by
    show (Fin.castSucc j : Fin 4) < (Fin.last 3 : Fin 4)
    exact j.isLt)

lemma frameAug_submatrix_last (ι : Coords3 → Coords) (x : Coords3) (v : Coords) (A : Fin 4) :
    (frameAug ι x v).submatrix A.succAbove (Fin.last 3).succAbove
      = (frameAug ι x 0).submatrix A.succAbove (Fin.last 3).succAbove := by
  ext i j
  simp only [Matrix.submatrix_apply, succAbove_last_eq, frameAug_castSucc]

noncomputable def cofactor (ι : Coords3 → Coords) (x : Coords3) (A : Fin 4) : ℝ :=
  (-1) ^ ((A : ℕ) + 3) *
    Matrix.det ((frameAug ι x 0).submatrix A.succAbove (Fin.last 3).succAbove)

theorem det_frameAug_eq_sum (ι : Coords3 → Coords) (x : Coords3) (v : Coords) :
    Matrix.det (frameAug ι x v) = ∑ A : Fin 4, cofactor ι x A * v A := by
  rw [Matrix.det_succ_column _ (Fin.last 3)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [frameAug_last, frameAug_submatrix_last, cofactor,
    show ((A : ℕ) + ((Fin.last 3 : Fin 4) : ℕ)) = (A : ℕ) + 3 from rfl]
  ring

noncomputable def cofNormal (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) : Coords :=
  Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A)

lemma gip_eq_mulVec {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (m v : Coords) :
    gip g (ι x) m v = ∑ b : Fin 4, Matrix.mulVec (g (ι x)) m b * v b := by
  have h1 : ∀ b : Fin 4, (∑ a : Fin 4, g (ι x) a b * m a)
      = Matrix.mulVec (g (ι x)) m b := by
    intro b
    rw [show Matrix.mulVec (g (ι x)) m b = ∑ a : Fin 4, g (ι x) b a * m a from rfl]
    exact Finset.sum_congr rfl fun a _ => by rw [metric_symm hs hx a b]
  rw [gip]
  calc ∑ a : Fin 4, ∑ b : Fin 4, g (ι x) a b * m a * v b
      = ∑ b : Fin 4, (∑ a : Fin 4, g (ι x) a b * m a) * v b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
    _ = ∑ b : Fin 4, Matrix.mulVec (g (ι x)) m b * v b :=
        Finset.sum_congr rfl fun b _ => by rw [h1 b]

lemma gip_cofNormal {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (v : Coords) :
    gip g (ι x) (cofNormal g ι x) v = ∑ A : Fin 4, cofactor ι x A * v A := by
  have hunit : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hmul : Matrix.mulVec (g (ι x))
        (Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A)) = fun A => cofactor ι x A := by
    rw [Matrix.mulVec_mulVec, ginv, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [gip_eq_mulVec hs ι x hx]
  rw [show cofNormal g ι x = Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A) from rfl,
    hmul]

lemma sum_mul_const_right {f : Fin 4 → Fin 4 → ℝ} (c : ℝ) (u : Fin 4 → ℝ) :
    (∑ A : Fin 4, ∑ B : Fin 4, f A B * (c * u B))
      = c * ∑ A : Fin 4, ∑ B : Fin 4, f A B * u B := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

lemma secondFundForm_smul (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (c : ℝ) (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι (fun y => c • n y) x a b = c * secondFundForm g ι n x a b := by
  simp only [secondFundForm, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_mul_const_right c (fun B => n x B)]
  ring

lemma cofNormal_orth {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (a : Fin 3) :
    gip g (ι x) (cofNormal g ι x) (fun A => jac34 ι x A a) = 0 := by
  rw [gip_cofNormal hs ι x hx]
  rw [← det_frameAug_eq_sum]
  refine Matrix.det_zero_of_column_eq (i := Fin.castSucc a) (j := Fin.last 3) ?_ ?_
  · intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · intro k
    rw [frameAug_castSucc, frameAug_last]

lemma connD_gip_jac {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connD g ι a b A x * jac34 ι x B d
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d := by
  simpa only [mul_assoc] using gauss_relation hs ι n x hx hι himm hnorm hunit a b d

lemma riemann_derivative_contraction_component (_hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (E : Fin 4) (b c d : Fin 3) :
    (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (pd C (christoffel g E D B) (ι x) -
        pd D (christoffel g E C B) (ι x))
        * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = (∑ B : Fin 4, ∑ D : Fin 4,
          jac34 ι x B b * jac34 ι x D d *
            pd3 c (fun y => christoffel g E D B (ι y)) x)
        - (∑ B : Fin 4, ∑ C : Fin 4,
            jac34 ι x B b * jac34 ι x C c *
              pd3 d (fun y => christoffel g E C B (ι y)) x) := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · have hswap : (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        pd C (christoffel g E D B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = ∑ B : Fin 4, ∑ D : Fin 4, ∑ C : Fin 4,
            pd C (christoffel g E D B) (ι x) * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun D _ => ?_
    have hfac : (∑ C : Fin 4,
        pd C (christoffel g E D B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = jac34 ι x B b * jac34 ι x D d *
            (∑ C : Fin 4,
              pd C (christoffel g E D B) (ι x) * jac34 ι x C c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [hfac, (pd3_comp c (christoffel g E D B) ι x (hΓ E D B) hιd).symm]
  · have hswap : (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        pd D (christoffel g E C B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            pd D (christoffel g E C B) (ι x) * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d := rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun C _ => ?_
    have hfac : (∑ D : Fin 4,
        pd D (christoffel g E C B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = jac34 ι x B b * jac34 ι x C c *
            (∑ D : Fin 4,
              pd D (christoffel g E C B) (ι x) * jac34 ι x D d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hfac, (pd3_comp d (christoffel g E C B) ι x (hΓ E C B) hιd).symm]

lemma riemann_derivative_contraction (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)) := by
  have hcomp := riemann_derivative_contraction_component (g := g) (ι := ι) (x := x)
    hx hι hΓ
  have hL : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ e : Fin 4,
          g (ι x) A e * jac34 ι x A a *
            (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
              (pd C (christoffel g e D B) (ι x) -
                pd D (christoffel g e C B) (ι x))
                * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d) := by
    simp only [Finset.sum_mul]
    rw [sum_comm_234 (fun A B C D e =>
      (g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)]
    refine Finset.sum_congr rfl fun A _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun C _ => ?_
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  rw [hL]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hcomp e b c d]

lemma connD_sub_pd3 (_hx : ι x ∈ U) (_hι : ContDiffAt ℝ 2 ι x)
    (c a : Fin 3) (A : Fin 4) :
    connD g ι c a A x - pd3 c (fun y => jac34 ι y A a) x
      = (Wmat g ι c x * jac34 ι x) A a := by
  rw [connD_unfold]
  ring

lemma quadratic_rhs_matrix (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ E : Fin 4,
      g (ι x) A E * jac34 ι x A a *
        ((∑ F : Fin 4,
            Wmat g ι c x E F *
              (connD g ι d b F x - pd3 d (fun y => jac34 ι y F b) x))
          - (∑ F : Fin 4,
              Wmat g ι d x E F *
                (connD g ι c b F x - pd3 c (fun y => jac34 ι y F b) x))))
      = (Matrix.transpose (jac34 ι x) * g (ι x) *
          ((Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x) *
            jac34 ι x)) a b := by
  have h1 : ∀ F : Fin 4,
      connD g ι d b F x - pd3 d (fun y => jac34 ι y F b) x
        = (Wmat g ι d x * jac34 ι x) F b :=
    fun F => connD_sub_pd3 hx hι d b F
  have h2 : ∀ F : Fin 4,
      connD g ι c b F x - pd3 c (fun y => jac34 ι y F b) x
        = (Wmat g ι c x * jac34 ι x) F b :=
    fun F => connD_sub_pd3 hx hι c b F
  simp only [h1, h2]
  have hWc : ∀ E : Fin 4,
      (∑ F : Fin 4, Wmat g ι c x E F *
        (Wmat g ι d x * jac34 ι x) F b)
        = (Wmat g ι c x * (Wmat g ι d x * jac34 ι x)) E b :=
    fun E => (Matrix.mul_apply).symm
  have hWd : ∀ E : Fin 4,
      (∑ F : Fin 4, Wmat g ι d x E F *
        (Wmat g ι c x * jac34 ι x) F b)
        = (Wmat g ι d x * (Wmat g ι c x * jac34 ι x)) E b :=
    fun E => (Matrix.mul_apply).symm
  simp only [hWc, hWd]
  rw [← Matrix.mul_assoc (Wmat g ι c x) (Wmat g ι d x) (jac34 ι x)]
  rw [← Matrix.mul_assoc (Wmat g ι d x) (Wmat g ι c x) (jac34 ι x)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← sum_connD_second ι x (Wmat g ι c x * Wmat g ι d x) (g (ι x)) a b]
  rw [← sum_connD_second ι x (Wmat g ι d x * Wmat g ι c x) (g (ι x)) a b]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]

lemma sum3_rot (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
      = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c := by
  have h1 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
      = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, f a b c :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  exact h1.trans Finset.sum_comm

lemma sum_jac_christoffel (c d : Fin 3) (e B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
      = (Wmat g ι c x * Wmat g ι d x) e B := by
  calc (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
        (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
      = ∑ C : Fin 4, ∑ D : Fin 4, ∑ f : Fin 4,
          jac34 ι x C c * jac34 ι x D d *
            (christoffel g e C f (ι x) * christoffel g f D B (ι x)) :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by
          rw [Finset.mul_sum]
    _ = ∑ f : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          jac34 ι x C c * jac34 ι x D d *
            (christoffel g e C f (ι x) * christoffel g f D B (ι x)) :=
        sum3_rot (fun C D f => jac34 ι x C c * jac34 ι x D d *
          (christoffel g e C f (ι x) * christoffel g f D B (ι x)))
    _ = ∑ f : Fin 4,
          (∑ C : Fin 4, christoffel g e C f (ι x) * jac34 ι x C c) *
            (∑ D : Fin 4, christoffel g f D B (ι x) * jac34 ι x D d) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by ring
    _ = ∑ f : Fin 4, Wmat g ι c x e f * Wmat g ι d x f B := by
        simp only [Wmat, Matrix.of_apply]
    _ = (Wmat g ι c x * Wmat g ι d x) e B := (Matrix.mul_apply).symm

lemma sum2_swap (f : Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, f a b) = ∑ a : Fin 4, ∑ b : Fin 4, f b a := by
  rw [Finset.sum_comm]

lemma sum_jac_christoffel_sub (c d : Fin 3) (e B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
       (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x))))
      = (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x) e B := by
  have hsplit : (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
       (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x))))
      = (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
          (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
        - ∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
          (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h2 : (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
        (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
      = (Wmat g ι d x * Wmat g ι c x) e B := by
    rw [sum2_swap (fun C D => jac34 ι x C c * jac34 ι x D d *
      (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))]
    rw [← sum_jac_christoffel (c := d) (d := c) (e := e) (B := B)]
    exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by ring
  rw [hsplit, Matrix.sub_apply, sum_jac_christoffel c d e B, h2]

lemma quadratic_lhs_entry (a b c d : Fin 3) (A B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, ∑ e : Fin 4,
      g (ι x) A e *
        ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
         (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
        * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = (g (ι x) * (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) A B
          * jac34 ι x A a * jac34 ι x B b := by
  rw [sum3_rot (fun C D e => g (ι x) A e *
        ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
         (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
        * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)]
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : (∑ C : Fin 4, ∑ D : Fin 4,
        g (ι x) A e *
          ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
           (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
          * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = g (ι x) A e * jac34 ι x A a * jac34 ι x B b *
          (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
            ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
             (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  rw [h, sum_jac_christoffel_sub c d e B]
  ring

lemma quadratic_lhs_matrix (_hx : ι x ∈ U) (_hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        ((∑ f : Fin 4,
            christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
          (∑ f : Fin 4,
            christoffel g e D f (ι x) * christoffel g f C B (ι x))))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (Matrix.transpose (jac34 ι x) * (g (ι x) *
          (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) *
            jac34 ι x) a b := by
  rw [← sum_mul_jac34 ι x
    (g (ι x) * (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) a b]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    quadratic_lhs_entry a b c d A B

lemma riemann_quadratic_contraction (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        ((∑ f : Fin 4,
            christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
          (∑ f : Fin 4,
            christoffel g e D f (ι x) * christoffel g f C B (ι x))))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ F : Fin 4,
                Wmat g ι c x E F *
                  (connD g ι d b F x -
                    pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by
  rw [quadratic_lhs_matrix hx hι a b c d, quadratic_rhs_matrix hx hι a b c d]
  simp only [Matrix.mul_assoc]

lemma riemann_pullback_eq_connD_values (_hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)
              + (∑ F : Fin 4,
                  Wmat g ι c x E F *
                    (connD g ι d b F x -
                      pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by
  have hexp : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
      = (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          (∑ e : Fin 4, g (ι x) A e *
            (pd C (christoffel g e D B) (ι x) -
              pd D (christoffel g e C B) (ι x)))
            * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * jac34 ι x D d)
        + (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            (∑ e : Fin 4, g (ι x) A e *
              ((∑ f : Fin 4,
                  christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
                (∑ f : Fin 4,
                  christoffel g e D f (ι x) * christoffel g f C B (ι x))))
              * jac34 ι x A a * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d) := by
    simp only [riemannLower, riemann, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, add_mul,
      sub_mul]
    ring
  rw [hexp, riemann_derivative_contraction hx hι hΓ a b c d,
    riemann_quadratic_contraction hx hι a b c d, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  ring

/-- One derivative slot of the chart curvature, contracted against its frame column, is the slice
derivative of the same Christoffel symbol: this is the chain rule `pd3_comp` with the frame factor
pulled out of the sum. -/
lemma sum_jac_mul_pd (ι : Coords3 → Coords) (x : Coords3)
    (hι : DifferentiableAt ℝ ι x) (φ : Coords → ℝ) (hφ : DifferentiableAt ℝ φ (ι x))
    (a : Fin 3) :
    (∑ A : Fin 4, jac34 ι x A a * pd A φ (ι x))
      = pd3 a (fun y => φ (ι y)) x := by
  rw [pd3_comp a φ ι x hφ hι]
  exact Finset.sum_congr rfl fun A _ => mul_comm _ _

/-- The two-leg pullback of the mixed chart curvature: contracting `riemann g E D A B` against the
frame columns `a` and `b` moves both derivative slots onto the slice, where the chain rule turns
`∂ Γ` into `pd3` of the Christoffel symbols composed with the immersion.  Only the quadratic part
keeps the ambient Christoffel symbols. -/
lemma riemann_pullback_two_legs (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (hι : DifferentiableAt ℝ ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (E D : Fin 4) (a b : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4,
      jac34 ι x A a * jac34 ι x B b * riemann g E D A B (ι x))
      = (∑ B : Fin 4, jac34 ι x B b *
            pd3 a (fun y => christoffel g E B D (ι y)) x)
        - (∑ A : Fin 4, jac34 ι x A a *
            pd3 b (fun y => christoffel g E A D (ι y)) x)
        + (∑ A : Fin 4, ∑ B : Fin 4, jac34 ι x A a * jac34 ι x B b *
            (∑ e : Fin 4, christoffel g E A e (ι x) * christoffel g e B D (ι x)))
        - (∑ A : Fin 4, ∑ B : Fin 4, jac34 ι x A a * jac34 ι x B b *
            (∑ e : Fin 4, christoffel g E B e (ι x) * christoffel g e A D (ι x))) := by
  -- the first derivative term, folded over `B`
  have hfirst :
      (∑ A : Fin 4, ∑ B : Fin 4,
        jac34 ι x A a * jac34 ι x B b * pd A (christoffel g E B D) (ι x))
        = ∑ B : Fin 4, jac34 ι x B b *
            pd3 a (fun y => christoffel g E B D (ι y)) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    calc (∑ A : Fin 4, jac34 ι x A a * jac34 ι x B b * pd A (christoffel g E B D) (ι x))
        = ∑ A : Fin 4,
            jac34 ι x B b * (jac34 ι x A a * pd A (christoffel g E B D) (ι x)) := by
          exact Finset.sum_congr rfl fun A _ => by ring
      _ = jac34 ι x B b *
            (∑ A : Fin 4, jac34 ι x A a * pd A (christoffel g E B D) (ι x)) := by
          rw [Finset.mul_sum]
      _ = jac34 ι x B b * pd3 a (fun y => christoffel g E B D (ι y)) x := by
          rw [sum_jac_mul_pd ι x hι (christoffel g E B D) (hΓ E B D) a]
  -- the second derivative term, folded over `A`
  have hsecond :
      (∑ A : Fin 4, ∑ B : Fin 4,
        jac34 ι x A a * jac34 ι x B b * pd B (christoffel g E A D) (ι x))
        = ∑ A : Fin 4, jac34 ι x A a *
            pd3 b (fun y => christoffel g E A D (ι y)) x := by
    refine Finset.sum_congr rfl fun A _ => ?_
    calc (∑ B : Fin 4, jac34 ι x A a * jac34 ι x B b * pd B (christoffel g E A D) (ι x))
        = ∑ B : Fin 4,
            jac34 ι x A a * (jac34 ι x B b * pd B (christoffel g E A D) (ι x)) := by
          exact Finset.sum_congr rfl fun B _ => by ring
      _ = jac34 ι x A a *
            (∑ B : Fin 4, jac34 ι x B b * pd B (christoffel g E A D) (ι x)) := by
          rw [Finset.mul_sum]
      _ = jac34 ι x A a * pd3 b (fun y => christoffel g E A D (ι y)) x := by
          rw [sum_jac_mul_pd ι x hι (christoffel g E A D) (hΓ E A D) b]
  simp only [riemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hfirst, hsecond]

/-- The second covariant derivative of the frame along the slice: `∇_c ∇_d J_b`, the covariant
derivative of `connD` itself.  This is the object the commutator identity is stated with; both the
Codazzi equation and the second-order Gauss identity are consequences of that identity, which is why
neither can be assembled without it. -/
noncomputable def connDD (g : MetricField) (ι : Coords3 → Coords) (c d b : Fin 3) (A : Fin 4)
    (x : Coords3) : ℝ :=
  pd3 c (fun y => connD g ι d b A y) x
    + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x

/-- The second covariant derivative is the first one applied to the first: no new data enters, only
the chart derivative and the connection matrix. -/
lemma connDD_eq (g : MetricField) (ι : Coords3 → Coords) (c d b : Fin 3) (A : Fin 4)
    (x : Coords3) :
    connDD g ι c d b A x
      = pd3 c (fun y => connD g ι d b A y) x
        + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x := rfl

/-- The second covariant derivative expanded through the Gauss formula.  Since `connD` is the sum of
the slice Christoffel term and the second-fundamental-form term, its chart derivative splits into the
derivative of the first and the derivative of the second, and no second derivative of the immersion
appears.  The two derivatives are kept unevaluated here; `pd3_sum_christoffel_jac` and
`pd3_secondFundForm_normal` evaluate them. -/
lemma connDD_expand {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x)
    (himm : ∀ y : Coords3, ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι y) v ≠ 0)
    (hnorm : ∀ y : Coords3, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ y : Coords3, gip g (ι y) (n y) (n y) = -1)
    (hdet : (g (ι x)).det ≠ 0) (c d b : Fin 3) (A : Fin 4) :
    connDD g ι c d b A x
      = pd3 c (fun y => ∑ c' : Fin 3,
            christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') x
        + pd3 c (fun y => secondFundForm g ι n y d b * n y A) x
        + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hhdet : (inducedMetric g ι x).det ≠ 0 :=
    (inducedMetric_isUnit_det_slice hs ι n x hx (himm x) (hnorm x) (hunit x)).ne_zero
  have hcont : ContinuousAt ι x := (hι.differentiableAt (by norm_num)).continuousAt
  have hu : ∀ᶠ y in 𝓝 x, ι y ∈ U := hcont.preimage_mem_nhds (hs.isOpen.mem_nhds hx)
  have hevC : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ι y :=
    (hι.eventually (by simp)).mono fun y hy => hy.of_le (by norm_num)
  have heq : (fun y => connD g ι d b A y) =ᶠ[𝓝 x] fun y =>
      (∑ c' : Fin 3, christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
        + secondFundForm g ι n y d b * n y A := by
    filter_upwards [hu, hevC] with y hy hcy
    exact gauss_formula hs ι n y hy hcy (himm y) (hnorm y) (hunit y) d b A
  have hdiffΓ : ∀ c' : Fin 3,
      DifferentiableAt ℝ (fun y => christoffel3 (inducedMetric g ι) c' d b y) x :=
    fun c' => christoffel3_inducedMetric_differentiableAt hs hx hι hhdet c' d b
  have hdiffJ : ∀ c' : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A c') x :=
    fun c' => jac34_differentiableAt hι2 A c'
  have hdiffS : DifferentiableAt ℝ
      (fun y => ∑ c' : Fin 3, christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') x := by
    have hall := DifferentiableAt.sum (u := Finset.univ)
      (A := fun c' y => christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
      (fun c' _ => (hdiffΓ c').mul (hdiffJ c'))
    have hfun : (fun y : Coords3 =>
        ∑ c' : Fin 3, christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
        = ∑ c' : Fin 3, fun y =>
          christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c' := rfl
    rw [hfun]
    exact hall
  have hdiffK : DifferentiableAt ℝ (fun y => secondFundForm g ι n y d b) x :=
    secondFundForm_differentiableAt hs hx hι hn hdet d b
  have hdiffN : DifferentiableAt ℝ (fun y => n y A) x := hn A
  rw [connDD_eq, pd3_congr heq]
  have h1 : pd3 c (fun y =>
      (∑ c' : Fin 3, christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
        + secondFundForm g ι n y d b * n y A) x
      = pd3 c (fun y => ∑ c' : Fin 3,
          christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') x
        + pd3 c (fun y => secondFundForm g ι n y d b * n y A) x :=
    pd3_add (a := c)
      (f := fun y => ∑ c' : Fin 3,
        christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
      (g := fun y => secondFundForm g ι n y d b * n y A) x hdiffS (hdiffK.mul hdiffN)
  rw [h1]

/-- The product rule inside the slice sum: the derivative of `Γ³_{c'db} J^A_{c'}` acts once on the
symbol and once on the Jacobian. -/
lemma pd3_sum_christoffel_jac {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ y : Coords3, ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι y) v ≠ 0)
    (hnorm : ∀ y : Coords3, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ y : Coords3, gip g (ι y) (n y) (n y) = -1)
    (c d b : Fin 3) (A : Fin 4) :
    pd3 c (fun y => ∑ c' : Fin 3,
        christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') x
      = ∑ c' : Fin 3,
          (pd3 c (fun y => christoffel3 (inducedMetric g ι) c' d b y) x * jac34 ι x A c'
            + christoffel3 (inducedMetric g ι) c' d b x
              * pd3 c (fun y => jac34 ι y A c') x) := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hhdet : (inducedMetric g ι x).det ≠ 0 :=
    (inducedMetric_isUnit_det_slice hs ι n x hx (himm x) (hnorm x) (hunit x)).ne_zero
  have hdiffΓ : ∀ c' : Fin 3,
      DifferentiableAt ℝ (fun y => christoffel3 (inducedMetric g ι) c' d b y) x :=
    fun c' => christoffel3_inducedMetric_differentiableAt hs hx hι hhdet c' d b
  have hdiffJ : ∀ c' : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A c') x :=
    fun c' => jac34_differentiableAt hι2 A c'
  rw [pd3_sum_finset (a := c)
    (F := fun c' y => christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') (x := x)
    (hF := fun c' _ => (hdiffΓ c').mul (hdiffJ c'))]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [pd3_mul (f := fun y => christoffel3 (inducedMetric g ι) c' d b y)
    (g := fun y => jac34 ι y A c') (hf := hdiffΓ c') (hg := hdiffJ c')]

/-- The product rule on the second-fundamental-form term: the derivative of `k_{db} n^A` acts once
on `k` and once on the normal. -/
lemma pd3_secondFundForm_normal {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x)
    (hdet : (g (ι x)).det ≠ 0) (c d b : Fin 3) (A : Fin 4) :
    pd3 c (fun y => secondFundForm g ι n y d b * n y A) x
      = pd3 c (fun y => secondFundForm g ι n y d b) x * n x A
        + secondFundForm g ι n x d b * pd3 c (fun y => n y A) x := by
  have hdiffK : DifferentiableAt ℝ (fun y => secondFundForm g ι n y d b) x :=
    secondFundForm_differentiableAt hs hx hι hn hdet d b
  have hdiffN : DifferentiableAt ℝ (fun y => n y A) x := hn A
  rw [pd3_mul (f := fun y => secondFundForm g ι n y d b) (g := fun y => n y A)
    (hf := hdiffK) (hg := hdiffN)]

/-- The second covariant derivative fully evaluated through the Gauss formula: the derivative acts on
the slice Christoffel symbols, the Jacobian, `k` and the normal, while the connection term is left as
it stands.  This is the shape the commutator identity cancels terms in. -/
lemma connDD_expand_two {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x)
    (himm : ∀ y : Coords3, ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι y) v ≠ 0)
    (hnorm : ∀ y : Coords3, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ y : Coords3, gip g (ι y) (n y) (n y) = -1)
    (hdet : (g (ι x)).det ≠ 0) (c d b : Fin 3) (A : Fin 4) :
    connDD g ι c d b A x
      = (∑ c' : Fin 3, (pd3 c (fun y => christoffel3 (inducedMetric g ι) c' d b y) x
            * jac34 ι x A c'
          + christoffel3 (inducedMetric g ι) c' d b x * pd3 c (fun y => jac34 ι y A c') x))
        + (pd3 c (fun y => secondFundForm g ι n y d b) x * n x A
          + secondFundForm g ι n x d b * pd3 c (fun y => n y A) x)
        + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x := by
  rw [connDD_expand hs hx hι hn himm hnorm hunit hdet,
    pd3_sum_christoffel_jac hs hx hι himm hnorm hunit,
    pd3_secondFundForm_normal hs hx hι hn hdet]

end WeakCosmicCensorship

end
