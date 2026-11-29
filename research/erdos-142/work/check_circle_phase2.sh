#!/usr/bin/env bash
# Run inside the matching Mathlib lake environment. Both sources are compiled
# from scratch; the temporary directory holds only the intermediate olean.
set -eu
script_dir=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$script_dir/../outputs" && pwd)
temp=$(mktemp -d)
trap 'rm -f "$temp/TorusHeight.olean"; rmdir "$temp"' EXIT
lean_path=$(lake env printenv LEAN_PATH)
lean_bin=$(lake env which lean)
(cd "$src" && LEAN_PATH="$lean_path" "$lean_bin" -o "$temp/TorusHeight.olean" TorusHeight.lean)
(cd "$src" && LEAN_PATH="$temp:$lean_path" "$lean_bin" CircleHeightOptimum.lean)
