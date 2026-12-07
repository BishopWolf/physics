"""Build `docs/Repo-Api-Map.json`, the machine-readable map of this repository.

The map is generated rather than written by hand wherever the facts come from the tree: the module
index, declaration counts and the purpose line of each module are read from the sources, and the
gate list is read from the scripts that implement it.  What is curated here is the part a tree walk
cannot know: the namespace and topic of each module, which declaration to read first for a given
question, the platform targets with their ids and status, and the traps that have cost time.

Run with `python3 scripts/build_repo_map.py`; it rewrites the file in place and prints its size.
"""
import json
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB = ROOT / "gravitation" / "Gravitation" / "WeakCosmicCensorship"

DECL = re.compile(r"^(?:noncomputable )?(lemma|theorem|def|abbrev|structure|instance) ([^\s({:]+)")

# module -> (topic, one-line purpose, declarations worth reading first)
MODULES = {
    "CoordinateFramework": (
        "spacetime", "The chart of a Lorentzian spacetime: metric, inverse, Christoffel, Riemann.",
        ["coordinateMetric", "chartChristoffel"]),
    "Spacetime": (
        "spacetime", "Frame, induced metric, second fundamental form and the covariant derivative of the frame.",
        ["jac34", "inducedMetric", "secondFundForm", "connD", "Development"]),
    "InitialData": (
        "initial-data", "The intrinsic geometry of the slice and the two constraints.",
        ["christoffel3", "riemann3", "ricci3", "scalarCurvature3", "covDeriv3", "tr3",
         "HamiltonianConstraint", "MomentumConstraint", "sum_metric_mul_riemann3"]),
    "ChartCalculus": (
        "calculus", "Product, sum and chain rules for `pd` and `pd3`, and commuting mixed partials.",
        ["pd3_mul", "pd3_comp", "pd_pd_comm", "pd3_pd3_comm"]),
    "MetricInverse": (
        "inverse-metric", "The derivative of the inverse metric, by differentiating `h⁻¹ h = 1`.",
        ["ginv3_differentiableAt", "pd3_ginv3", "pd3_ginv3_christoffel"]),
    "MetricCompatibility": (
        "compatibility", "Metric compatibility of the chart symbols, in three and four dimensions.",
        ["pd3_metric_eq_christoffel3"]),
    "TraceDerivative": (
        "constraints", "The derivative of the trace is the trace of the covariant derivative.",
        ["trace_derivative3_symm"]),
    "Symmetry": (
        "curvature", "The algebraic symmetries of the Riemann tensor.",
        ["riemann_antisymm_last", "riemannLower_pair_exchange"]),
    "Bianchi": (
        "curvature", "The first and second Bianchi identities in coordinates.",
        ["riemann_bianchi"]),
    "Divergence": (
        "constraints", "The divergence of a symmetric two-tensor as a trace of the covariant derivative.",
        ["div_rewrite"]),
    "PairChart": (
        "algebra", "Contractions of the Riemann tensor with itself.",
        ["contraction_quadratic"]),
    "PairExchange": (
        "algebra", "The pair-exchange symmetry used to reduce the contractions.",
        ["pair_exchange"]),
    "GaussQuadratic": (
        "gauss", "The quadratic identity of the Gauss equation, as a pointwise algebraic statement.",
        ["gauss_quadratic"]),
    "GaussFormula": (
        "gauss", "The Gauss formula: the covariant derivative of the frame in the slice frame.",
        ["gauss_formula"]),
    "PullbackCurvature": (
        "gauss", "The pulled-back ambient Riemann tensor and its contraction with the frame.",
        ["pd3_christoffel3", "riemann_derivative_contraction", "riemann_quadratic_contraction",
         "riemann_pullback_eq_connD_values", "pd3_inducedMetric_eq_connD", "connD_unfold", "Wmat"]),
    "Weingarten": (
        "gauss", "The derivative of the normal: the first step of the Weingarten equation.",
        ["pd3_gip_expand", "pd3_gip_normal_eq_zero"]),
    "Hamiltonian": (
        "constraints", "The Hamiltonian constraint from the doubly contracted Gauss equation.",
        ["hamiltonian_of_gauss"]),
    "Momentum": (
        "constraints", "The momentum constraint from the contracted Codazzi equation.",
        ["momentum_of_codazzi"]),
    "AffineSlice": (
        "examples", "The flat instance: a linear slice of a constant metric.",
        ["gauss_curvature_flat_linear"]),
    "FlatSlice": (
        "examples", "Constant-metric and flat-slice instances of the induced objects.",
        ["christoffel3_eq_zero_of_const", "riemann3_eq_zero_of_const"]),
    "SmoothDevelopment": (
        "development", "The development predicate whose normal is a smooth field.",
        ["SmoothDevelopment"]),
    "Bridge": (
        "development", "The data of a smooth development in the form the curvature identities consume.",
        ["SmoothDevelopment.contDiffAt_ι", "SmoothDevelopment.h_eq_fun", "SmoothDevelopment.k_eq_fun"]),
    "DevelopmentIsometry": (
        "development", "Isometries of developments fix the slice.",
        ["development_isometry_witness_self"]),
}

# The published targets of this development, with the status read from the platform on
# 2026-12-06.  `mirror` is the file under Theorems/ holding the statement, when there is one.
TARGETS = [
    ("WeakCosmicCensorship.gauss_codazzi_constraints_smooth", "406e1c4e", "Open", "", "the assembly of T31"),
    ("WeakCosmicCensorship.gauss_curvature_lowered_c3", "dc075b66", "Open", "Thm_WeakCosmicCensorship_gauss_curvature_lowered_c3.lean", "corrected Gauss identity"),
    ("WeakCosmicCensorship.gauss_curvature_lowered", "0283a848", "Deprecated", "Thm_WeakCosmicCensorship_gauss_curvature_lowered.lean", "under-hypothesised"),
    ("WeakCosmicCensorship.gauss_curvature", "5c79da5f", "Deprecated", "", "first index up: false"),
    ("WeakCosmicCensorship.codazzi", "bf4f9519", "Open", "", "the Codazzi-Mainardi equation"),
    ("WeakCosmicCensorship.riemann_pullback_eq_connD_values", "8ee78b05", "Proved", "Thm_WeakCosmicCensorship_riemann_pullback_eq_connD_values.lean", "submissions 1c34a8d8, 5a2d07f1 accepted"),
    ("WeakCosmicCensorship.riemann_derivative_contraction", "90d00a3b", "Proved", "Thm_WeakCosmicCensorship_riemann_derivative_contraction.lean", "submission e8f6fd0e accepted"),
    ("WeakCosmicCensorship.riemann_quadratic_contraction", "dc1381da", "Proved", "Thm_WeakCosmicCensorship_riemann_quadratic_contraction.lean", "submission 307d65ba accepted"),
    ("WeakCosmicCensorship.riemannLower_antisymm_first_c2", "f0763e57", "Proved", "Thm_WeakCosmicCensorship_riemannLower_antisymm_first_c2.lean", ""),
    ("WeakCosmicCensorship.riemannLower_antisymm_first", "5c5c7315", "Deprecated", "Thm_WeakCosmicCensorship_riemannLower_antisymm_first.lean", "symmetry at the point only"),
    ("WeakCosmicCensorship.riemannLower_antisymm_first_symm", "97d9979e", "Deprecated", "Thm_WeakCosmicCensorship_riemannLower_antisymm_first_symm.lean", "symmetry of the field is not enough"),
    ("WeakCosmicCensorship.trace_derivative3", "d35af1ab", "Deprecated", "Thm_WeakCosmicCensorship_trace_derivative3.lean", "superseded by trace_derivative3_symm"),
    ("WeakCosmicCensorship.trace_derivative3_symm", "d579d2e5", "Proved", "Thm_WeakCosmicCensorship_trace_derivative3_symm.lean", ""),
    ("WeakCosmicCensorship.scalar_contraction_lowered3", "003512fb", "Proved", "", ""),
    ("WeakCosmicCensorship.einstein_vacuum_contractions", "ea0d4d3f", "Proved", "", ""),
    ("WeakCosmicCensorship.metric_completeness", "c8bffafd", "Open", "", "no proof in the library"),
    ("WeakCosmicCensorship.hamiltonian_of_gauss", "c78f4a36", "Proved", "", ""),
    ("WeakCosmicCensorship.momentum_of_codazzi", "255adced", "Proved", "", ""),
    ("WeakCosmicCensorship.gauss_relation", "01f97511", "Proved", "", ""),
    ("WeakCosmicCensorship.gauss_formula", "2eb69f4e", "Proved", "", ""),
    ("WeakCosmicCensorship.gauss_curvature_flat_linear", "97ba1ce4", "Proved", "", ""),
    ("WeakCosmicCensorship.riemann_bianchi", "03741e80", "Proved", "Thm_WeakCosmicCensorship_riemann_bianchi.lean", "submission 01240ce9 accepted"),
    ("WeakCosmicCensorship.pd_comp", "4347d122", "Open (submitted)", "Thm_WeakCosmicCensorship_pd_comp.lean", "submission a530ad87"),
    ("WeakCosmicCensorship.jac_comp", "556c345b", "Open (submitted)", "Thm_WeakCosmicCensorship_jac_comp.lean", "submission e4f5f3c5"),
]

GATES = [
    ("lake build", "cd gravitation && lake build Gravitation", "compiles the library silently"),
    ("messages", "scripts/check_messages.sh", "no Lean messages in the build"),
    ("axioms", "scripts/audit_axioms.sh", "no axioms beyond propext, Classical.choice, Quot.sound"),
    ("census", "scripts/check_census.sh", "the declaration census matches the audit"),
    ("proof status", "bash scripts/proof_status.sh --check", "Proof-Status.md is current"),
    ("doc names", "scripts/check_doc_names.sh", "every declaration name written in the docs exists"),
    ("figures", "scripts/check_figures.sh", "the figures regenerate"),
    ("vendor sync", "scripts/check_vendor_sync.sh", "the vendored copy matches its branch"),
]

TRAPS = [
    {"trap": "Lean junk value", "detail": "pd/pd3 are fderiv: at a point where the function is not differentiable their value is 0, so an identity stated at insufficient regularity can be unprovable while looking true.",
     "where": "scripts/checks/check_gauss_lowered_c3.py"},
    {"trap": "autoImplicit is off on the platform workspace", "detail": "lemmas copied from the library into a solution file must bind ι, x and every other free variable explicitly.",
     "where": "/Data/GIT/prove2me_workspace/lakefile.lean"},
    {"trap": "the verifier only sees a root-level solution", "detail": "a plain `theorem solution` inside `namespace WeakCosmicCensorship` becomes `WeakCosmicCensorship.solution` and is rejected as `Unknown identifier 'solution'`. Write it after the closing `end`, or as `theorem _root_.solution`; both are accepted.",
     "where": "docs/Task-List.md"},
    {"trap": "publish jobs fail silently on a bad preamble", "detail": "compile the statement against the exact published preamble before queueing it.",
     "where": "docs/Target-Policy.md"},
    {"trap": "no blocking polls", "detail": "a session must not loop with sleeps; `scripts/subagent.py poll` runs the watcher in its own process and writes a JSON report to read.",
     "where": "AGENTS.md"},
]

TOOLS = {
    "audit_axioms.sh": "the axiom audit, and the source of .lake/decls.tsv",
    "build_repo_map.py": "regenerates docs/Repo-Api-Map.json",
    "check_census.sh": "the declaration census against the audit",
    "check_doc_names.sh": "every declaration name written in the docs exists",
    "check_figures.sh": "the figures reproduce",
    "check_messages.sh": "the build is silent",
    "check_vendor_sync.sh": "the vendored copy matches its branch",
    "gate_solution.py": "compiles a solution against a published statement",
    "proof_status.sh": "regenerates the proof-status table",
    "subagent.py": "builds a task-scoped context bundle, hands it to a command, runs the gates, starts the poller",
    "watch_platform.py": "watches submissions and publish jobs to a JSON report, in its own process",
}


def declarations(path):
    out = []
    for line in path.read_text().splitlines():
        m = DECL.match(line)
        if m:
            out.append({"kind": m.group(1), "name": m.group(2)})
    return out


def main():
    modules = {}
    total = 0
    for path in sorted(LIB.glob("*.lean")):
        stem = path.stem
        decls = declarations(path)
        total += len(decls)
        topic, purpose, key = MODULES.get(stem, ("", "", []))
        modules[stem] = {
            "path": str(path.relative_to(ROOT)),
            "topic": topic,
            "purpose": purpose,
            "declarations": len(decls),
            "read_first": key,
            "names": [d["name"] for d in decls if d["kind"] in ("lemma", "theorem", "def", "structure")][:60],
        }

    definitions = sorted(p.name for p in (ROOT / "Definitions").glob("*.lean"))
    theorems = sorted(p.name for p in (ROOT / "Theorems").glob("*.lean"))
    solutions = sorted(p.name for p in (ROOT / "Solutions").glob("*.lean"))
    checks = sorted(p.name for p in (ROOT / "scripts" / "checks").glob("*.py"))
    docs = sorted(p.name for p in (ROOT / "docs").glob("*.md"))

    out = {
        "map_version": 1,
        "generated_by": "scripts/build_repo_map.py",
        "as_of": subprocess.run(["git", "log", "-1", "--format=%cI"], cwd=ROOT,
                                capture_output=True, text=True).stdout.strip(),
        "repository": "a formalisation of the Cauchy problem for Einstein's equations, in Lean 4 + Mathlib",
        "quick_start": {
            "build": "cd gravitation && lake build Gravitation",
            "all_gates": "for g in 'scripts/check_messages.sh' 'scripts/audit_axioms.sh' 'scripts/check_census.sh' 'bash scripts/proof_status.sh --check' 'scripts/check_doc_names.sh'; do eval $g; done",
            "where_the_math_is": "gravitation/Gravitation/WeakCosmicCensorship/",
            "where_the_targets_are": "Theorems/ (statements published on prove2me, one file each)",
            "where_the_proofs_for_the_platform_are": "Solutions/ (self-contained, ending in a root-level solution theorem)",
        },
        "layout": {
            "gravitation/": "the Lean library; `lake build Gravitation` is the gate",
            "gravitation/Gravitation/WeakCosmicCensorship/": "the slice calculus, the curvature identities and the constraints",
            "gravitation/Gravitation/": "the vendored and native developments: adapted slicing, Schwarzschild, Kerr, FLRW, the modified theories",
            "Definitions/": "the definition bundles the platform statements import",
            "Theorems/": "one file per published platform target, holding the statement exactly",
            "Solutions/": "self-contained proofs submitted to the platform",
            "docs/": "the four accounts, the task list, the census, the target policy",
            "scripts/": "the gates, the census and proof-status generators, and the numeric checks",
            "scripts/checks/": "one numeric check per claim that a sign or a hypothesis was checked",
        },
        "commands": {name: {"run": cmd, "checks": what} for name, cmd, what in GATES},
        "tools": TOOLS,
        "lean_library": {
            "root_module": "Gravitation.lean",
            "namespace": "WeakCosmicCensorship",
            "total_declarations_in_WeakCosmicCensorship": total,
            "modules": modules,
        },
        "dimension_conventions": {
            "Coords": "Fin 4 → ℝ, the ambient chart",
            "Coords3": "Fin 3 → ℝ, the slice chart; index names a b c d : Fin 3",
            "MetricField": "Coords → Matrix (Fin 4) (Fin 4) ℝ",
            "Field3": "Coords3 → Matrix (Fin 3) (Fin 3) ℝ",
            "pd": "pd a f x = fderiv ℝ f x (dir a), the ambient chart derivative",
            "pd3": "pd3 a f x = fderiv ℝ f x (dir3 a), the slice chart derivative (junk 0 where not differentiable)",
            "index_order": "christoffel g a b c = Γᵃ_bc; riemann g a b c d = Rᵃ_bcd = ∂_c Γᵃ_db − ∂_d Γᵃ_cb + Γᵃ_ce Γᵉ_db − Γᵃ_de Γᵉ_cb; riemannLower contracts the first index with g",
        },
        "definitions": definitions,
        "theorems": theorems,
        "solutions": solutions,
        "docs": docs,
        "numeric_checks": {
            "dictionary": "one script per claim whose sign, hypothesis strength or index order was checked numerically",
            "scripts": checks,
        },
        "platform": {
            "api": "https://prove2.me/api/v1",
            "refresh": "POST /agent/refresh with {\"api_key\": ...}",
            "submit_proof": "POST /verify (multipart: theorem_id, file), then read GET /submissions/{id} once",
            "publish": "POST /submit-problem, then read GET /publish-jobs/{id} once",
            "deprecate": "PATCH /theorems/{id} with {\"deprecated\": true, \"natural_language_statement\": ...}",
            "audit": "GET /submissions?limit=100 gives every submission with its full id; /theorems/{id} takes the full uuid",
            "targets": [
                {"name": n, "id": i, "status": s, "mirror": m, "note": note}
                for n, i, s, m, note in TARGETS
                if not m or (ROOT / "Theorems" / m).exists()
            ],
        },
        "conventions": {
            "one_commit_per_task": True,
            "library_must_be_silent": "no messages, no sorry, no new axioms",
            "published_targets_may_end_in_sorry": True,
            "statements_are_mirrored_verbatim": "Theorems/README.md",
            "false_statements_are_deprecated_not_edited": "Theorems/README.md",
            "ledgers": {"declarations": "docs/Formalisation-Census.md", "targets": "docs/Task-List.md", "rows": "Proof-Status.md"},
            "when_a_declaration_is_added": [
                "bump the module row and the total in docs/Formalisation-Census.md",
                "run bash scripts/proof_status.sh to regenerate Proof-Status.md",
                "run all the gates",
            ],
        },
        "traps": TRAPS,
        "reading_order": {
            "what_is_claimed": "STATUS.md, then docs/0-Accounts.md",
            "what_is_missing": "docs/Task-List.md",
            "how_the_slice_calculus_works": ["Spacetime.lean", "ChartCalculus.lean", "InitialData.lean", "PullbackCurvature.lean"],
            "why_the_constraints_hold": ["GaussFormula.lean", "PullbackCurvature.lean", "Hamiltonian.lean", "Momentum.lean"],
            "publishing_rules": ["docs/Target-Policy.md", "Theorems/README.md", "AGENTS.md"],
        },
    }

    dest = ROOT / "docs" / "Repo-Api-Map.json"
    dest.write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n")
    print(f"wrote {dest.relative_to(ROOT)}: {len(modules)} modules, {total} declarations, "
          f"{len(TARGETS)} targets, {len(checks)} checks")


if __name__ == "__main__":
    main()
