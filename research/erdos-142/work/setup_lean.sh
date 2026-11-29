set -euo pipefail
scratch=$(mktemp -d /var/tmp/lefttosolve-lean.XXXXXXXX)
printf '%s\n' "$scratch" > lean-location.txt
export ELAN_HOME="$scratch/elan"
export PATH="$ELAN_HOME/bin:$PATH"
export XDG_CACHE_HOME="$scratch/cache"
curl -fsSL --retry 2 'https://github.com/leanprover/elan/releases/download/v4.4.0/elan-x86_64-unknown-linux-gnu.tar.gz' -o "$scratch/elan.tar.gz"
echo "0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2  $scratch/elan.tar.gz" | sha256sum -c -
tar -xzf "$scratch/elan.tar.gz" -C "$scratch"
"$scratch/elan-init" -y --no-modify-path --default-toolchain none
elan toolchain install leanprover/lean4:v4.33.1
lean +leanprover/lean4:v4.33.1 --version
mkdir "$scratch/formal"
git -C "$scratch/formal" init -q
git -C "$scratch/formal" fetch -q --depth 1 https://github.com/google-deepmind/formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$scratch/formal" checkout -q FETCH_HEAD
cd "$scratch/formal"
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic
