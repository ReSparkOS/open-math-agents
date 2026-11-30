#!/usr/bin/env bash
# Run from the research/erdos-142 directory.
set -euo pipefail
audit=$(mktemp -d)
compiler=${CXX:-g++}
threads=${OMP_NUM_THREADS:-4}
build() {
    local stage=$1
    shift
    "$compiler" -O3 -std=c++17 "$@" "work/$stage.cpp" -o "$audit/$stage"
}

build phase7_seven_intersections
"$audit/phase7_seven_intersections" --classify "$audit/orbits.txt"
build phase7_seven_catalogue_referee
"$audit/phase7_seven_catalogue_referee" "$audit/orbits.txt"
build phase7_three_layers
"$audit/phase7_three_layers" "$audit/orbits.txt" "$audit/opposites.txt" "$audit/triples.txt"
build phase7_three_layers_referee
"$audit/phase7_three_layers_referee" "$audit/orbits.txt" "$audit/opposites.txt" "$audit/triples.txt"
build phase25_partner_referee
"$audit/phase25_partner_referee" "$audit/orbits.txt" "$audit/regenerated-partners.tsv"
LC_ALL=C sort "$audit/regenerated-partners.tsv" | sha256sum
build phase8_mixed56_join
"$audit/phase8_mixed56_join" "$audit/orbits.txt" "$audit/regenerated-partners.tsv"
build phase25_short_referee -fopenmp
OMP_NUM_THREADS="$threads" "$audit/phase25_short_referee" "$audit/opposites.txt"
python3 work/phase8_tag_deficits.py

