set -eu
loc=$(cat lean-location.txt)
for root in "$loc/formal/.lake/packages/mathlib/Mathlib/Data/List" "$loc/elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Init/Data/List"; do
  grep -R -nE 'subperm_iff|Subperm.*(Nodup|exists)|Nodup.subperm|subperm_of.*subset|subperm_ext|perm_append.*diff' "$root" | head -35
done
