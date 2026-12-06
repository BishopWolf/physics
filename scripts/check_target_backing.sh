#!/usr/bin/env bash
# The published contraction targets must remain consequences of the library.
#
# `WeakCosmicCensorship.riemann_derivative_contraction` and
# `WeakCosmicCensorship.riemann_quadratic_contraction` are proved in
# `Gravitation/WeakCosmicCensorship/PullbackCurvature.lean`.  The statements below are the
# published ones, copied from `Theorems/Thm_WeakCosmicCensorship_riemann_*_contraction.lean`,
# so a change to either library lemma's statement that breaks the correspondence fails here
# rather than in a submission.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
cd "$root/gravitation"

tmp="TargetBacking.lean"
trap 'rm -f "$tmp"' EXIT

cat > "$tmp" <<'LEAN'
import Gravitation.WeakCosmicCensorship.PullbackCurvature

open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

example {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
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
                    pd3 d (fun y => christoffel g E C B (ι y)) x)) :=
  riemann_derivative_contraction hx hι hΓ a b c d

example {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (a b c d : Fin 3) :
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
                      pd3 c (fun y => jac34 ι y F b) x))) :=
  riemann_quadratic_contraction hx hι a b c d

end WeakCosmicCensorship
LEAN

if lake env lean "$tmp"; then
    echo "PASS: the library proves the published derivative and quadratic contraction statements."
else
    echo "FAIL: the library lemmas no longer prove the published contraction statements."
    exit 1
fi
