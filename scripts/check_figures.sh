#!/usr/bin/env bash
# Check that every figure script reproduces the committed SVG.
#
# A figure that no longer matches its script is a claim about data that the code
# cannot produce.  Each script writes its SVG into the current directory, so they
# are run in a scratch directory and the result is compared with docs/figures/.
#
# Exits nonzero if any figure differs or a script fails.
set -euo pipefail
cd "$(dirname "$0")/.."

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

cp docs/figures/*.py "$tmp"/
for script in docs/figures/*.py; do
    name="$(basename "$script" .py)"
    (cd "$tmp" && python3 "$(basename "$script")" >/dev/null)
done

status=0
for svg in "$tmp"/*.svg; do
    name="$(basename "$svg")"
    if ! cmp -s "$svg" "docs/figures/$name"; then
        echo "FAIL: docs/figures/$name does not match its script"
        status=1
    fi
done
[ "$status" -eq 0 ] && echo "PASS: every figure matches its script"
exit "$status"
