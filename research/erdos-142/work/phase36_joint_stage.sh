#!/usr/bin/env bash
# In a pinned Lake project: bash /path/to/work/phase36_joint_stage.sh /path/to/old-project-oleans[:...]
set -eu
this=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
: "${1:?supply the project dependencies including ParametricSlantOld, ThreeSupportGeometry and RefinedTileHeight}"
python3 "$this/phase36_joint_widen.py" "$this/../outputs" "$build"
bin=$(lake env which lean)
math=$(lake env printenv LEAN_PATH)
version=$("$bin" --version)
[[ $version = *'version 4.33.1,'* ]]
revision=$(git -C .lake/packages/mathlib rev-parse HEAD)
[[ $revision = 0df444a360eaa60ab8c11dca51a86af692955474 ]]
printf '%s\nMathlib %s\n' "$version" "$revision"
export LEAN_PATH=$build:$1:$math
cd "$build"
for f in JointRidgeParameters JointRidgeGeometry JointRidgeTile; do
    "$bin" -o "$f.olean" "$f.lean"
done
