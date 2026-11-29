set -eu
scratch=$(cat lean-location.txt)
export ELAN_HOME="$scratch/elan"
export PATH="$ELAN_HOME/bin:$PATH"
export XDG_CACHE_HOME="$scratch/cache"
cd "$scratch/formal"
lake exe cache get Mathlib.Combinatorics.Additive.CauchyDavenport
