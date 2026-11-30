#!/usr/bin/env bash
# In a Lake project with the recorded Mathlib checkout:
#   bash work/phase19_check_shifted_cut.sh
# PIN optionally names a directory containing elan/ and formal/. BUILD, if set,
# must be empty; otherwise the fresh objects are removed after the run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ -n ${PIN:-} ]]; then
    PIN=$(cd "$PIN" && pwd)
    export ELAN_HOME="$PIN/elan" PATH="$PIN/elan/bin:$PATH"
    cd "$PIN/formal"
fi
if [[ -n ${BUILD:-} ]]; then
    mkdir -p "$BUILD"
    BUILD=$(cd "$BUILD" && pwd)
    [[ -z $(ls -A "$BUILD") ]] || { echo 'BUILD must be empty' >&2; exit 1; }
else
    BUILD=$(mktemp -d)
    trap 'rm -rf -- "$BUILD"' EXIT
fi
unset LEAN_PATH LEAN_SRC_PATH
version=$(git -C .lake/packages/mathlib rev-parse HEAD)
expected=0df444a360eaa60ab8c11dca51a86af692955474
[[ $version = "$expected" ]] || { echo "Expected Mathlib $expected, found $version" >&2; exit 1; }
bin=$(lake env which lean)
version_text=$("$bin" --version)
[[ $version_text = *'version 4.33.1,'* ]] || { echo "$version_text" >&2; exit 1; }
deps=$(lake env printenv LEAN_PATH)
printf '%s\nMathlib %s\n' "$version_text" "$version"
python3 -u "$here/${1:-phase19_shifted_audit.py}" "$here/../outputs" "$BUILD" "$bin" "$deps"
