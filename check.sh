#!/bin/sh
set -eu
cd "$(dirname "$0")"

if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != --fetch-cache ]; }; then
  printf 'Usage: %s [--fetch-cache]\n' "$0" >&2
  exit 2
fi

lake=lake
if [ -x .lake/toolchain/bin/lake ]; then
  lake=.lake/toolchain/bin/lake
fi

if grep -nE '\b(sorry|admit|sorryAx)\b' BoundedRay.lean Audit.lean BoundedRay/*.lean; then
  printf '%s\n' 'Proof placeholder found in the Lean sources.' >&2
  exit 1
fi

if [ "$#" -eq 1 ]; then
  modules=$(sed -n 's/^import \(Mathlib\..*\)$/\1/p' BoundedRay/*.lean | sort -u)
  # The module names are fixed Lean identifiers, separated by newlines.
  # shellcheck disable=SC2086
  "$lake" exe cache get $modules
fi

"$lake" build BoundedRay
audit=$("$lake" env lean Audit.lean)
printf '%s\n' "$audit"
if [ "$audit" != "$(cat AXIOMS.txt)" ]; then
  printf '%s\n' 'The Lean axiom audit differs from AXIOMS.txt.' >&2
  exit 1
fi
