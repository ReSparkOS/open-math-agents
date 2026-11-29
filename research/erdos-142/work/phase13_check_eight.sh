#!/usr/bin/env bash
# Invoke from a Lake project with the pinned Mathlib dependencies available.
# The underlying verifier creates an empty build directory by default.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/phase10_check_seven_height.sh" \
  NarrowLayerGluing AnisotropicMidpoint PerspectiveMidpoint RefinedPerspectiveRank \
  RefinedRowGeometry RefinedTileHeight RefinedOldHeight SevenRowGeometry \
  SevenScoreReturns SevenTileHeight RefinedTileArea SevenTileArea \
  IntegerHeightSlice RadixHeightSlope HaarOffsetCount HeavyHeightSlice \
  TileHaarMass RadixBoundOptimization SevenCoefficient PlanarTileIntegerBound \
  EightScoreReturns EightTileArea ZeroTagExtension EightPolygonIntegerBound
