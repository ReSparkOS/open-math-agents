#!/usr/bin/env bash
# Run from a Lean 4.33.1 Lake project with the pinned Mathlib dependencies built.
# Optionally pass the path to that Lake project as the first argument.
set -eu
sources=$(cd "$(dirname "$0")/../outputs" && pwd)
project=$(cd "${1:-.}" && pwd)
cd "$project"
lean_bin=$(lake env lean --print-prefix)/bin/lean
mathlib_path=$(lake env printenv LEAN_PATH)
build=$(mktemp -d)
trap 'rm -f -- "$build"/*; rmdir -- "$build"' EXIT
export LEAN_PATH="$build:$mathlib_path"
cd "$sources"
"$lean_bin" --version
modules=(
  CubicSiftingCounterexampleChecks
  CubicSiftProgressionAudit CubicSiftLocalAudit CubicSiftOneSiteAudit CubicSiftTailAudit
  CubicSiftMixedNormAudit CubicSiftTensorAudit CubicSiftRealKernelAudit
  CubicSiftSemigroupAudit CubicSiftMomentAudit CubicSiftProductMomentAudit
  CubicSiftClipAudit CubicSiftSubgroupDensityAudit CubicSiftEndpointCostAudit
  CubicSiftSamplingStabilityAudit CubicSiftBoundedDifferencesAudit
  CubicSiftSamplingMeanAudit CubicSiftSimultaneousAudit CubicSiftUniformRoundingAudit
  CubicSiftWeightedInputAudit CubicSiftRoundingScaleAudit CubicSiftRoundedInputAudit
  CubicSiftCrtWitnessAudit CubicSiftCyclicTransportAudit CubicSiftCyclicRefutation
  CubicSiftLocalBohrAudit CubicSiftLocalWitnessAudit CubicSiftSuccessAudit CubicSiftLocalRefutation
)
for name in "${modules[@]}"; do
  printf '\n%s\n' "$name.lean"
  "$lean_bin" -j1 -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
