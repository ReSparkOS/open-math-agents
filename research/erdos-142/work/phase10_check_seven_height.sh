#!/usr/bin/env bash
# Run inside a matching Mathlib Lake project; optionally set PIN to a directory
# with elan/ and formal/. Set BUILD to retain compiled modules across runs.
set -eu
root=$(cd "$(dirname "$0")/../outputs" && pwd)
if [ -n "${PIN:-}" ]; then
  export ELAN_HOME="$PIN/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
  cd "$PIN/formal"
fi
if [ -z "${BUILD:-}" ]; then
  BUILD=$(mktemp -d)
  trap 'rm -rf -- "$BUILD"' EXIT
else
  mkdir -p -- "$BUILD"
  BUILD=$(cd "$BUILD" && pwd)
fi
bin=$(lake env which lean)
path=$(lake env printenv LEAN_PATH)
if [ "$#" -eq 0 ]; then
  set -- NarrowLayerGluing AnisotropicMidpoint PerspectiveMidpoint RefinedPerspectiveRank \
    RefinedRowGeometry RefinedTileHeight RefinedOldHeight SevenRowGeometry \
    SevenScoreReturns SevenTileHeight RefinedTileArea SevenTileArea \
    IntegerHeightSlice RadixHeightSlope HaarOffsetCount HeavyHeightSlice \
    TileHaarMass RadixBoundOptimization SevenPolygonIntegerBound SevenCoefficient SevenPolygonBaseTwo
fi
"$bin" --version
cd "$root"
for module in "$@"; do
  LEAN_PATH="$BUILD:$path" "$bin" -j1 -o "$BUILD/$module.olean" "$module.lean"
done
