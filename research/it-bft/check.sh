#!/usr/bin/env bash
# Run from any directory with Lean 4.10.0 on PATH or an absolute LEAN_BIN.
set -euo pipefail
cd "$(dirname "$0")"
compiler="${LEAN_BIN:-lean}"
base="$(mktemp -d)"
trap 'rm -rf -- "$base"' EXIT
export LEAN_PATH="$base"
"$compiler" --version
for unit in ThreeGroups Echo Layered Protocol Uniform Bridge Operational
do
    printf '\nChecking %s.lean\n' "$unit"
    "$compiler" -DwarningAsError=true -o "$base/$unit.olean" "$unit.lean" 2>&1 | tee "$base/$unit.log"
    if grep -Eq 'sorryAx|declaration uses .*sorry|panic|^error:' "$base/$unit.log"; then
        exit 1
    fi
done
printf '\nAll Lean modules passed.\n'
