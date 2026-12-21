#!/bin/sh
# Check in a fresh directory. Neither a previous build nor a local Mathlib
# installation is needed. Run with Lean 4.12.0 or use the Elan pin.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
export LEAN_PATH="$out"
modules="Lower TowerGraph Gadget Layer Gap Exact Polynomial Code Color Two TwoFull TightTwo"
clean_build() {
    for module in $modules; do
        if [ -f "$out/$module.olean" ]; then
            rm -f "$out/$module.olean"
        fi
    done
    rmdir "$out"
}
trap clean_build EXIT
lean --version
for module in $modules; do
    echo "Checking $module.lean"
    report=$(lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean") ||
        { printf '%s\n' "$report"; exit 1; }
    if [ -n "$report" ]; then printf '%s\n' "$report"; fi
    expected=$(awk '/^#print axioms / {n++} END {print n+0}' "$module.lean")
    printf '%s\n' "$report" | awk -v expected="$expected" '
      /depends on axioms:/ {
        seen++
        sub(/^.*depends on axioms: \[/,"")
        sub(/\]$/,"")
        n=split($0,a,", ")
        for (i=1;i<=n;i++)
          if (a[i]!="propext" && a[i]!="Classical.choice" && a[i]!="Quot.sound") bad=1
      }
      END {exit (seen!=expected || bad)}
    ' || { echo "Unexpected axiom report in $module.lean" >&2; exit 1; }
    case "$module" in
        Code) required="exact_times factor_two_false arbitrary_gain" ;;
        TwoFull) required="Four.two_rounds" ;;
        TightTwo) required="Tight.sharp_two" ;;
        *) required="" ;;
    esac
    for name in $required; do
        printf '%s\n' "$report" | grep -Fq "'Broadcast.$name' depends on axioms:" ||
            { echo "Missing theorem report for $name" >&2; exit 1; }
    done
done
echo "Lean checks and axiom audit passed."
