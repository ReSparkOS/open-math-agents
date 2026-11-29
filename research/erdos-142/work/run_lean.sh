set -eu
scratch=$(cat lean-location.txt)
file=$(realpath "${1:-Base19.lean}")
export ELAN_HOME="$scratch/elan"
export PATH="$ELAN_HOME/bin:$PATH"
cd "$scratch/formal"
exec lake env lean -j1 "$file"
