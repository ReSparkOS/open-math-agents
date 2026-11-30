#!/usr/bin/env bash
# Run from the repository root with the pinned project and its compiled
# project dependencies. PIN and MODULES can point to other local locations.
set -euo pipefail
root=$(pwd)
module=${1:-TopPatchTransfer}
case "$module" in TopPatchTransfer|UpperCornerCoefficient|CappedCornerMass|CappedCornerCoefficient) ;; *) exit 2 ;; esac
pin=${PIN:?Set PIN to the parent of the pinned formal and elan directories}
modules=${MODULES:-$pin/phase9modules}
export ELAN_HOME="$pin/elan" PATH="$pin/elan/bin:$PATH"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp "$root/outputs/$module.lean" "$build/$module.lean"
cd "$pin/formal"
lean=$(lake env which lean)
export LEAN_PATH="$modules:$root/work/phase34_lean:$(lake env printenv LEAN_PATH)"
"$lean" --version
git -C .lake/packages/mathlib rev-parse HEAD
cd "$build"
"$lean" -o "$module.olean" "$module.lean"
cp "$module.olean" "$modules/$module.olean"
