#!/usr/bin/env bash
# Pass a built Lake project using mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "${1:?pass the pinned Lake project directory}"
build=$(mktemp -d)
trap 'rm -f "$build/PlanarSectionAverage.olean" "$build/PlanarLayerDeficit.olean"; rmdir "$build"' EXIT
bin=$(lake env which lean)
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
"$bin" --version
for name in PlanarSectionAverage PlanarLayerDeficit; do
  "$bin" -R "$root/outputs" -o "$build/$name.olean" "$root/outputs/$name.lean"
done

