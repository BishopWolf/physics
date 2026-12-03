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

ALLOW = (
    # Lean and Mathlib names used in prose about the kernel
    "Classical.", "Quot.", "Lean.", "native_decide", "propext",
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
        if any(name.startswith(prefix) for prefix in ALLOW):
            continue
        if name.endswith((".lean", ".sh", ".md", ".yml", ".toml", ".json",
                          ".spv", ".comp", ".c", ".svg")):
            continue
        if name in modules or name in declared or name.split(".")[-1] in declared:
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
