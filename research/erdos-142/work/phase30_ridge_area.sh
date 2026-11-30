#!/usr/bin/env bash
# Run from a Lake project with Mathlib at the recorded pin. Set PIN if the
# Lean checkout is held separately in PIN/formal with an elan tree in PIN/elan.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
exec bash "$here/phase19_check_shifted_cut.sh" phase30_ridge_area_audit.py
