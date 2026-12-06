#!/usr/bin/env python3
"""Gate a prove2me solution against the statement stored on the platform.

The verifier looks up the root name ``solution``.  A file that opens
``namespace WeakCosmicCensorship`` and writes ``theorem solution`` defines
``WeakCosmicCensorship.solution`` instead, and the submission is rejected with
``Unknown identifier 'solution'``.  This script checks the root name, fetches
the published ``formal_statement``, replaces its ``sorry`` with a call to
``solution``, and compiles the resulting file in the platform workspace.

Usage
-----
    scripts/gate_solution.py <theorem_id> <solution.lean>
    scripts/gate_solution.py <theorem_id> <solution.lean> --keep-check

Credentials are read from ``P2M_TOKEN``/``P2M_API_BASE`` when set, otherwise
from ``<workspace>/credentials.json``.  The workspace defaults to
``../prove2me_workspace`` next to this repository and can be overridden with
``P2M_WORKSPACE`` or ``--workspace``.

Exit status is 0 only when the stored statement and the solution agree.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import NoReturn
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parent.parent


def fail(message: str, code: int = 1) -> NoReturn:
    print(f"FAIL: {message}", file=sys.stderr)
    raise SystemExit(code)


def load_credentials(workspace: Path) -> dict:
    path = workspace / "credentials.json"
    if not path.exists():
        fail(f"no credentials file at {path}")
    try:
        return json.loads(path.read_text())
    except json.JSONDecodeError as exc:
        fail(f"cannot parse {path}: {exc}")


def resolve_api(workspace: Path) -> tuple[str, str]:
    creds = load_credentials(workspace)
    base = os.environ.get("P2M_API_BASE") or creds.get("api_base")
    if not base:
        fail("no API base: set P2M_API_BASE or credentials.json:api_base")
    token = os.environ.get("P2M_TOKEN")
    if not token:
        cached = Path("/tmp/p2m_token")
        if cached.exists():
            token = cached.read_text().strip()
    if not token:
        token = creds.get("access_token")
    if not token:
        fail("no API token: set P2M_TOKEN or credentials.json:access_token")
    return base.rstrip("/"), token


def fetch_theorem(base: str, token: str, theorem_id: str) -> dict:
    request = Request(
        f"{base}/theorems/{theorem_id}",
        headers={"Authorization": f"Bearer {token}"},
    )
    try:
        with urlopen(request) as response:
            return json.load(response)
    except HTTPError as exc:
        fail(f"GET /theorems/{theorem_id} returned {exc.code}: {exc.read().decode()[:500]}")
    except URLError as exc:
        fail(f"cannot reach {base}: {exc}")


def top_level_colon(text: str) -> int:
    """Index of the first colon outside (), {}, and [] in ``text``."""
    depth = 0
    for index, char in enumerate(text):
        if char in "({[":
            depth += 1
        elif char in ")}]":
            depth -= 1
        elif char == ":" and depth == 0:
            return index
    return -1


def binder_groups(header: str) -> list[str]:
    """Split a theorem header into its top-level binder groups."""
    groups: list[str] = []
    depth = 0
    start = 0
    for index, char in enumerate(header):
        if char in "({[":
            if depth == 0:
                start = index
            depth += 1
        elif char in ")}]":
            depth -= 1
            if depth == 0:
                groups.append(header[start : index + 1])
    return groups


def explicit_binders(formal_statement: str, theorem_name: str) -> list[str]:
    """Names of the explicit binders of the stored theorem, in order.

    Implicit binders are omitted: they are inferred from the explicit ones and
    from the goal, and omitting them avoids depending on their order.
    """
    short = theorem_name.rsplit(".", 1)[-1]
    match = re.search(r"\btheorem\s+" + re.escape(short) + r"\b", formal_statement)
    if not match:
        fail(f"stored statement does not declare theorem {short}")
    rest = formal_statement[match.end() :]
    colon = top_level_colon(rest)
    if colon < 0:
        fail(f"cannot find the type colon of theorem {short}")
    names: list[str] = []
    for group in binder_groups(rest[:colon]):
        if not group.startswith("("):
            continue
        inner = group[1:-1]
        split = top_level_colon(inner)
        if split < 0:
            continue
        for name in inner[:split].split():
            name = name.strip()
            if name and name != "_":
                names.append(name)
    return names


def root_solution_decl(solution: str) -> bool:
    """Whether the file declares ``theorem solution`` with no namespace open.

    The verifier looks up the unqualified name ``solution``.  A file that opens
    ``namespace WeakCosmicCensorship`` and writes ``theorem solution`` there
    defines ``WeakCosmicCensorship.solution`` and is rejected with ``Unknown
    identifier 'solution'``.  Two spellings put it at the root and are accepted:
    a plain ``theorem solution`` after the namespace is closed (what the
    generated packages use), and ``theorem _root_.solution`` anywhere.
    """
    depth = 0
    for line in solution.splitlines():
        stripped = line.strip()
        if stripped.startswith("namespace "):
            depth += 1
        elif stripped == "end" or stripped.startswith("end "):
            depth = max(depth - 1, 0)
        elif re.match(r"(theorem|lemma)\s+_root_\.solution\b", stripped):
            return True
        elif depth == 0 and re.match(r"(theorem|lemma)\s+solution\b", stripped):
            return True
    return False


def build_check(solution: str, formal_statement: str, theorem_name: str) -> tuple[str, list[str]]:
    if not root_solution_decl(solution):
        fail(
            "solution file does not declare a root-level `solution`: write "
            "`theorem solution` after the closing `end`, or `theorem "
            "_root_.solution`. A namespaced `theorem solution` becomes "
            "`WeakCosmicCensorship.solution` and is rejected with `Unknown "
            "identifier 'solution'`"
        )
    short = theorem_name.rsplit(".", 1)[-1]
    pattern = re.compile(r"\btheorem\s+" + re.escape(short) + r"\b")
    if not pattern.search(formal_statement):
        fail(f"stored statement does not declare theorem {short}")
    check = pattern.sub("theorem _check", formal_statement, count=1)
    args = explicit_binders(formal_statement, theorem_name)
    call = " ".join(["solution", *args]) if args else "solution"
    check, count = re.subn(
        r":=\s*by\s+sorry\b",
        f":= by\n  exact {call}",
        check,
        count=1,
    )
    if count != 1:
        fail("stored statement does not end in `:= by sorry`")
    return solution.rstrip() + "\n\n" + check.rstrip() + "\n", args


def platform_conditions(solution: str) -> str:
    """The submitted text as the verifier elaborates it.

    The platform elaborates every submission with `autoImplicit false`, so an identifier that is
    bound by neither an explicit binder nor a `variable` is an error there even when the local
    workspace would silently accept it as an implicit.  Reproducing the option here is what catches
    that before a submission is spent.
    """
    lines = solution.splitlines(True)
    imports = [index for index, line in enumerate(lines) if line.startswith("import ")]
    if not imports:
        return "set_option autoImplicit false\n" + solution
    lines.insert(imports[-1] + 1, "\nset_option autoImplicit false\n")
    return "".join(lines)


def compile_text(workspace: Path, text: str, timeout: int, prefix: str) -> tuple[bool, str]:
    handle = tempfile.NamedTemporaryFile(
        "w", suffix=".lean", prefix=prefix, dir=workspace, delete=False
    )
    path = Path(handle.name)
    try:
        handle.write(text)
        handle.close()
        completed = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=workspace,
            env=lean_env(),
            text=True,
            capture_output=True,
            timeout=timeout,
        )
        return completed.returncode == 0, completed.stdout + completed.stderr
    finally:
        path.unlink(missing_ok=True)


def lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    lake = elan_bin / "lake"
    if lake.exists():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
    return env


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("theorem_id", help="platform theorem id")
    parser.add_argument("solution", type=Path, help="solution file with root `_root_.solution`")
    parser.add_argument(
        "--workspace",
        type=Path,
        default=Path(os.environ.get("P2M_WORKSPACE", ROOT.parent / "prove2me_workspace")),
        help="platform workspace containing lakefile (default: ../prove2me_workspace)",
    )
    parser.add_argument(
        "--timeout", type=int, default=300, help="Lean compile timeout in seconds (default: 300)"
    )
    parser.add_argument("--keep-check", action="store_true", help="keep the generated check file")
    args = parser.parse_args()

    solution_path = args.solution.resolve()
    if not solution_path.exists():
        fail(f"no solution file at {solution_path}")
    workspace = args.workspace.resolve()
    if not any((workspace / name).exists() for name in ("lakefile.toml", "lakefile.lean")):
        fail(f"no lakefile in workspace {workspace}")

    base, token = resolve_api(workspace)
    theorem = fetch_theorem(base, token, args.theorem_id)
    theorem_name = theorem.get("theorem_name", "")
    formal = theorem.get("formal_statement", "")
    if not theorem_name or not formal:
        fail("platform response lacks theorem_name or formal_statement")

    solution = solution_path.read_text()
    if "set_option autoImplicit" in solution:
        fail(
            "solution touches `autoImplicit`; the platform elaborates with it off, so bind every "
            "variable explicitly (a `variable ... {x : T}` line or explicit binders) instead"
        )
    check, binders = build_check(solution, formal, theorem_name)

    handle = tempfile.NamedTemporaryFile(
        "w", suffix=".lean", prefix="Gate_", dir=workspace, delete=False
    )
    check_path = Path(handle.name)
    try:
        handle.write(check)
        handle.close()
        print(f"target:  {theorem_name} ({theorem.get('status', 'unknown')})")
        print(f"solution: {solution_path}")
        print(f"explicit binders: {' '.join(binders) if binders else '(none)'}")
        print(f"check:   {check_path}")
        ok, out = compile_text(
            workspace, platform_conditions(solution), args.timeout, "GateRaw_"
        )
        if not ok:
            print(out, end="")
            fail(
                "solution does not compile as the platform elaborates it "
                "(autoImplicit false): bind every variable explicitly"
            )
        print("PASS: solution compiles with the platform's autoImplicit=false")
        completed = subprocess.run(
            ["lake", "env", "lean", str(check_path)],
            cwd=workspace,
            env=lean_env(),
            text=True,
            capture_output=True,
            timeout=args.timeout,
        )
        if completed.stdout:
            print(completed.stdout, end="")
        if completed.stderr:
            print(completed.stderr, end="", file=sys.stderr)
        if completed.returncode != 0:
            fail(f"gate failed for {theorem_name}", completed.returncode)
        print(f"PASS: {theorem_name} matches the stored statement")
        return 0
    except subprocess.TimeoutExpired:
        fail(f"Lean timed out after {args.timeout}s")
    finally:
        if args.keep_check:
            print(f"kept check file: {check_path}")
        else:
            check_path.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
