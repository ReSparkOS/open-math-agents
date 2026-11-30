#!/usr/bin/env bash
# Usage: bash work/check_ekl_four_digit.sh /path/to/pinned/mathlib-or-lake-project
set -eu
case $# in
  1) ;;
  *) echo "Pass a Lake project with the pinned Mathlib already built." >&2; exit 2 ;;
esac
sources="$(cd "$(dirname "$0")/../outputs" && pwd)"
project="$(cd "$1" && pwd)"
scratch="$(mktemp -d)"
trap 'rm -f "$scratch"/*.lean "$scratch"/*.olean; rmdir "$scratch"' EXIT
cp "$sources/EKLFourDigitRows.lean" "$sources/EKLFourDigitWords.lean" "$scratch/"
cd "$project"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
package_path="$(lake env printenv LEAN_PATH)"
lean_binary="$(lake env which lean)"
cd "$scratch"
export LEAN_PATH="$scratch:$package_path"
"$lean_binary" --version
sha256sum EKLFourDigitRows.lean EKLFourDigitWords.lean
"$lean_binary" -o EKLFourDigitRows.olean EKLFourDigitRows.lean
"$lean_binary" -o EKLFourDigitWords.olean EKLFourDigitWords.lean
