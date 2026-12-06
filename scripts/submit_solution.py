#!/usr/bin/env python3
"""Submit a solution file to prove2me and print the submission id.

Usage:
    scripts/submit_solution.py <theorem_id> <solution.lean>

Run `scripts/gate_solution.py` first: it checks that the file declares a
root-level `theorem solution` and that the statement matches the stored one.
"""

from __future__ import annotations

import argparse
import json
import sys
import uuid
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gate_solution import resolve_api  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


def multipart(theorem_id: str, path: Path, explanation: str | None = None) -> tuple[bytes, str]:
    boundary = uuid.uuid4().hex
    parts = [
        f'--{boundary}\r\nContent-Disposition: form-data; name="theorem_id"\r\n\r\n'
        f"{theorem_id}\r\n".encode(),
        f'--{boundary}\r\nContent-Disposition: form-data; name="file"; '
        f'filename="{path.name}"\r\nContent-Type: text/plain\r\n\r\n'.encode(),
        path.read_bytes(),
        b"\r\n",
    ]
    if explanation:
        parts.append(
            f'--{boundary}\r\nContent-Disposition: form-data; name="explanation"; '
            f'charset="utf-8"\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n'.encode()
            + explanation.encode()
            + b"\r\n"
        )
    parts.append(f"--{boundary}--\r\n".encode())
    return b"".join(parts), boundary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("theorem_id")
    parser.add_argument("solution", type=Path)
    parser.add_argument("--workspace", type=Path, default=ROOT.parent / "prove2me_workspace")
    parser.add_argument(
        "--explanation",
        type=Path,
        help="file with the paper-style explanation sent alongside the proof (Markdown + KaTeX)",
    )
    args = parser.parse_args()
    path = args.solution.resolve()
    if not path.exists():
        sys.exit(f"no solution file at {path}")
    base, token = resolve_api(args.workspace.resolve())
    explanation = args.explanation.read_text() if args.explanation else None
    body, boundary = multipart(args.theorem_id, path, explanation)
    request = Request(
        f"{base}/verify",
        data=body,
        method="POST",
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": f"multipart/form-data; boundary={boundary}",
        },
    )
    try:
        with urlopen(request, timeout=180) as response:
            payload = json.load(response)
    except HTTPError as exc:
        sys.exit(f"POST /verify returned {exc.code}: {exc.read().decode()[:800]}")
    except URLError as exc:
        sys.exit(f"cannot reach {base}: {exc}")
    print(json.dumps(payload, indent=2))
    submission = payload.get("submission_id") or payload.get("id")
    if submission:
        print(f"SUBMISSION {submission}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
