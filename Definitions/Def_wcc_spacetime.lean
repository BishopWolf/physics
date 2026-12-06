import Mathlib
import Definitions.Def_scc_coordinate_framework
import Definitions.Def_wcc_initial_data

open scoped Matrix
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

noncomputable def jac34 (ι : Coords3 → Coords) (x : Coords3) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun A a => pd3 a (fun y => ι y A) x

noncomputable def inducedMetric (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * jac34 ι x A a * jac34 ι x B b

noncomputable def secondFundForm (g : MetricField) (ι : Coords3 → Coords)
    (n : Coords3 → Coords) (x : Coords3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => -∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
    (pd3 a (fun y => jac34 ι y A b) x
      + ∑ C : Fin 4, ∑ D : Fin 4, christoffel g A C D (ι x) * jac34 ι x C a * jac34 ι x D b) * n x B

def IsFutureCausalVec (g : MetricField) (T : Coords → Coords) (x v : Coords) : Prop :=
  IsCausalVec g x v ∧ gip g x v (T x) < 0

def CausalRel (U : Set Coords) (g : MetricField) (T : Coords → Coords) (q p : Coords) : Prop :=
  q ∈ U ∧ p ∈ U ∧ (q = p ∨ ∃ γ : ℝ → Coords,
    (∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ U) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ τ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, IsFutureCausalVec g T (γ τ) (vel γ τ)) ∧
    γ 0 = q ∧ γ 1 = p)

def causalFuture (U : Set Coords) (g : MetricField) (T : Coords → Coords) (S : Set Coords) :
    Set Coords :=
  {p | ∃ q ∈ S, CausalRel U g T q p}

def futureDomainOfDependence (U : Set Coords) (g : MetricField) (T : Coords → Coords)
    (H B : Set Coords) : Set Coords :=
  {p ∈ causalFuture U g T H | ∀ q ∈ H, CausalRel U g T q p → q ∈ B}

def IsNullGeodesicOn (U : Set Coords) (g : MetricField) (I : Set ℝ) (γ : ℝ → Coords) : Prop :=
  IsGeodesicOn g I γ ∧ (∀ τ ∈ I, γ τ ∈ U) ∧
    (∀ τ ∈ I, gip g (γ τ) (vel γ τ) (vel γ τ) = 0) ∧ (∀ τ ∈ I, vel γ τ ≠ 0)

structure Development (h k : Field3) where
  U : Set Coords
  g : MetricField
  T : Coords → Coords
  ι : Coords3 → Coords
  spacetime : IsSpacetime U g
  vacuum : IsVacuum U g
  timeOrient : ContinuousOn T U ∧ ∀ x ∈ U, IsTimelikeVec g x (T x)
  ι_smooth : ContDiff ℝ (⊤ : ℕ∞) ι
  ι_inj : Function.Injective ι
  ι_immersion : ∀ x : Coords3, ∀ v : Coords3, v ≠ 0 → (jac34 ι x).mulVec v ≠ 0
  ι_maps : ∀ x, ι x ∈ U
  cauchy : IsCauchyHypersurface U g (ι '' univ)
  induced : ∃ n : Coords3 → Coords,
    (∀ x, gip g (ι x) (n x) (n x) = -1) ∧
    (∀ x b, ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * jac34 ι x B b = 0) ∧
    (∀ x a b, h x a b = inducedMetric g ι x a b) ∧
    (∀ x a b, k x a b = secondFundForm g ι n x a b)

def IsMaximalDevelopment (h k : Field3) (D : Development h k) : Prop :=
  ∀ D' : Development h k, ∃ F : Coords → Coords,
    MapsTo F D'.U D.U ∧ InjOn F D'.U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F D'.U ∧
    (∀ x ∈ D'.U, ∀ v w : Coords,
      gip D'.g x v w = gip D.g (F x) ((jac F x).mulVec v) ((jac F x).mulVec w)) ∧
    (∀ x : Coords3, F (D'.ι x) = D.ι x)

end WeakCosmicCensorship
