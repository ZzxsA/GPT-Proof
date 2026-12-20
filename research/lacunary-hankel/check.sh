#!/usr/bin/env sh
# Run from any working directory with Lean 4 and its standard library.
set -eu
cd "$(dirname "$0")"
lean --version
for src in Lacunary.lean Hankel.lean; do
  echo "Checking $src"
  report=$(lean -DwarningAsError=true "$src") || { echo "$report"; exit 1; }
  echo "$report"
  # Each printed dependency list must contain only standard Lean principles.
  if ! echo "$report" | awk '
    /depends on axioms:/ {
      count++
      gsub(/^.*depends on axioms: /,"")
      gsub(/propext|Classical[.]choice|Quot[.]sound/,"")
      gsub(/\[|\]|,| /,"")
      if (length) bad=1
    }
    END { exit (bad || !count) }
  '; then
    echo "Missing or unexpected axiom report for $src" >&2
    exit 1
  fi
done
