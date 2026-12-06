#!/usr/bin/env bash
# Check that every declaration name written in the front matter exists.
#
# The papers contain no identifiers, but README.md, STATUS.md, Proof-Status.md
# and docs/*.md do, and a name that no longer exists is a claim that no longer
# holds.  This collects every declaration the Lean sources define and every
# module they live in, then reports backticked tokens that resolve to neither.
#
# A token is accepted when its last component is a declared name, or when it is
# a module path of an existing file, or when it is in the allowlist below
# (environment variables, external namespaces, command names, versions).
#
# Exits nonzero if anything is unresolved.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 - <<'PY'
import glob
import os
import re
import sys

SOURCES = glob.glob("gravitation/Gravitation/**/*.lean", recursive=True) + \
          glob.glob("gravitation/vendor/**/*.lean", recursive=True)
DOCS = ["README.md", "STATUS.md", "Proof-Status.md"] + \
       sorted(glob.glob("docs/*.md"))

DECL = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(?:lemma|theorem|def|structure|abbrev|instance|class|inductive)\s+"
    r"([A-Za-z_][A-Za-z0-9_.']*)")

declared = set()
for path in SOURCES:
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            match = DECL.match(line)
            if match:
                name = match.group(1)
                declared.add(name)
                declared.add(name.split(".")[-1])

NS = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)")
for path in SOURCES:
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            match = NS.match(line)
            if match:
                declared.add(match.group(1).split(".")[-1])

modules = set()
for path in SOURCES:
    rel = path.split("gravitation/", 1)[1]
    for prefix in ("Gravitation/", "vendor/Gravitation/"):
        if rel.startswith(prefix):
            rel = rel[len(prefix):]
            break
    modules.add("Gravitation." + rel[:-5].replace("/", "."))

# The platform-side Definitions are part of the repository too, and the docs cite them by
# their definition name (wcc_connD, scc_coordinate_framework, ...) as well as by module path.
for path in sorted(glob.glob("Definitions/*.lean")):
    stem = os.path.basename(path)[len("Def_"):-len(".lean")]
    declared.add(stem)
    stack = []
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            ns = NS.match(line)
            if ns:
                stack.append(ns.group(1))
                continue
            if line.startswith("end"):
                if stack:
                    stack.pop()
                continue
            match = DECL.match(line)
            if match:
                name = match.group(1)
                declared.add(name)
                declared.add(name.split(".")[-1])
                if stack:
                    declared.add(".".join(stack) + "." + name)

# Published platform targets live outside the library sources, but every one of them has a
# statement file under Theorems/, and the docs name them by their qualified Lean name, so
# harvest those statements too.
for path in sorted(glob.glob("Theorems/*.lean")):
    stack = []
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            ns = NS.match(line)
            if ns:
                stack.append(ns.group(1))
                declared.add(ns.group(1).split(".")[-1])
                continue
            if line.startswith("end"):
                if stack:
                    stack.pop()
                continue
            match = DECL.match(line)
            if match:
                name = match.group(1)
                declared.add(name)
                declared.add(name.split(".")[-1])
                if stack:
                    declared.add(".".join(stack) + "." + name)

ALLOW = (
    # Lean and Mathlib names used in prose about the kernel
    "Classical.", "Quot.", "Lean.", "native_decide", "propext",
    # Mathlib names cited when explaining which lemma the proof uses
    "Finset.", "Fin.", "Matrix.", "ContinuousLinearMap.", "Ring.", "Real.",
    "hasFDerivAt_", "fderiv_apply", "linear_combination", "module_doc_lint",
    "theorem_lint",
    # file stems and platform-side module names
    "Def_", "Thm_", "Sol_", "Definitions.", "Theorems.txt", "references.bib",
    # the name every platform solution must carry
    "solution",
    # platform targets and workspace-only lemmas the task list cites without a statement
    # file under Theorems/; their authority is the platform record, not this repository
    "choquet_bruhat_geroch", "codazzi_from_parts", "codazzi_normal_term",
    "constraints_from_gauss_codazzi", "development_isometry_witness_self",
    "development_local_uniqueness", "development_normal_sign",
    "development_secondFundForm_sign", "gauss_curvature",
    "gauss_curvature_lowered_from_parts", "gauss_quadratic_frame",
    "pd3_christoffel_comp", "pd3_christoffel_deriv_pair", "pd3_connD",
    "pd3_connD_sum", "pd3_secondFundForm_comp", "riemann3_lowered_firstKind",
    "schwarzschild_interior_coordinate_frame_contraction",
    "smoothDevelopment_to_development", "stress_energy_divergence_free_chart",
    "trace_derivative3_symm", "wcc_complete_null_infinity", "wcc_smooth_development",
    # the numerical pass and the toolchain
    "GL_ARB", "VK_ICD", "torchvulkan", "shaderc", "libvulkan", "lake",
    "scripts", "v4.", "tensor.comp", "gr_vulkan",
    # other people's developments cited in STATUS.md
    "QIQTH", "TataSatyaPratheek", "Physlib.", "PhyslibAlpha.",
    "Gravitation.Physics", "Geodesics.",
)

TOKEN = re.compile(r"`([A-Za-z][A-Za-z0-9_.']*)`")
bad = {}
for path in DOCS:
    if not os.path.exists(path):
        continue
    with open(path, encoding="utf-8") as handle:
        text = handle.read()
    for match in TOKEN.finditer(text):
        name = match.group(1)
        if "_" not in name and "." not in name:
            continue
        tail = name.split(".")[-1]
        if any(name.startswith(prefix) or tail.startswith(prefix) for prefix in ALLOW):
            continue
        if name.endswith((".lean", ".sh", ".md", ".yml", ".toml", ".json",
                          ".spv", ".comp", ".c", ".svg")):
            continue
        if name in modules or name in declared or name.split(".")[-1] in declared:
            continue
        if any(module.endswith("." + name) for module in modules):
            continue
        # a namespace-qualified name whose tail is declared anywhere is fine
        bad.setdefault(name, set()).add(path)

if bad:
    print("FAIL: declaration names in the written front matter that do not exist:")
    for name in sorted(bad):
        print("  %-52s %s" % (name, ", ".join(sorted(bad[name]))))
    sys.exit(1)

print("PASS: every declaration name in the front matter exists "
      "(%d names collected from %d files)." % (len(declared), len(SOURCES)))
PY
