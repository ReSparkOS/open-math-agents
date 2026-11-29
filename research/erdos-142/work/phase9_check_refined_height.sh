#!/usr/bin/env bash
# Run with bash inside a compatible Mathlib Lake project. A local pin location
# may instead be provided as the first argument (directory with elan/ and formal/).
# A second argument keeps the module files for a downstream Lean theorem.
set -eu
script_dir=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$script_dir/../outputs" && pwd)
if [ "$#" -ge 1 ]; then
  pinned=$(cd "$1" && pwd)
  export ELAN_HOME="$pinned/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
  cd "$pinned/formal"
fi
bin=$(lake env which lean)
path=$(lake env printenv LEAN_PATH)
if [ "$#" -ge 2 ]; then
  mkdir -p -- "$2"
  cache=$(cd "$2" && pwd)
else
  cache=$(mktemp -d)
  trap 'rm -rf -- "$cache"' EXIT
fi
"$bin" --version
cd "$src"
for module in PerspectiveMidpoint RefinedPerspectiveRank RefinedRowGeometry AnisotropicMidpoint; do
  LEAN_PATH="$path" "$bin" -j1 -o "$cache/$module.olean" "$module.lean"
done
LEAN_PATH="$cache:$path" "$bin" -j1 -o "$cache/RefinedTileHeight.olean" RefinedTileHeight.lean
LEAN_PATH="$cache:$path" "$bin" -j1 -o "$cache/RefinedOldHeight.olean" RefinedOldHeight.lean
