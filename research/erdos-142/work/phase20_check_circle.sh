#!/usr/bin/env bash
# Same clean Lean 4.33.1 / Mathlib pin as the shifted tile.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
exec bash "$here/phase19_check_shifted_cut.sh" phase20_circle_audit.py
