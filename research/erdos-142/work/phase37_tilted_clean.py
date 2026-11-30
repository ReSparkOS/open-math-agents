"""Fresh kernel check of the tilted seam headline and its ordinary-set consequence.

Run from the pinned Lake project: bash /path/to/work/phase19_check_shifted_cut.sh phase37_tilted_clean.py
"""
from hashlib import sha256
from pathlib import Path
import os
import sys

if len(sys.argv) != 5 or any(Path(sys.argv[2]).iterdir()):
    raise ValueError("expected: source directory, empty build directory, Lean, Mathlib LEAN_PATH")

from phase19_shifted_audit import axiom_reports, build_roots, closure, compile_module, compiled

headline = "TiltedSeamHeadline"
details, files = closure([headline])
# Fail if a project-local source could silently resolve to a prebuilt Mathlib-path module.
for directory in map(Path, sys.argv[4].split(os.pathsep)):
    for module in details:
        if (directory / (module + ".olean")).is_file():
            raise ValueError(f"prebuilt project module on dependency path: {module}")
graph = build_roots([headline])
if set(compiled) != set(graph):
    raise ValueError("compiled project sources do not equal the transitive headline imports")

required = {
    "TiltedSeamMass": ["TiltedSeamMass.old_mass", "TiltedSeamMass.new_mem",
                        "TiltedSeamMass.new_mass", "TiltedSeamMass.total_mass"],
    "TiltedSeamOldSum": ["TiltedSeamOldSum.no_old_sum"],
    "TiltedSeamReturn": ["TiltedSeamFrame.mixed_gain", "TiltedSeamFrame.old_new"],
    "TiltedSeamCoefficient": ["TiltedSeamCoefficient.coefficient_bounds"],
    headline: [headline + ".explicit_integer_lower_bound"],
}
for module, names in required.items():
    for name in names:
        if name not in axiom_reports[module]:
            raise ValueError(f"missing axiom report for {name}")
        print(name, sorted(axiom_reports[module][name]))
scope = Path(__file__).with_name("phase37_tilted_interval_scope.lean").read_bytes()
reports = compile_module("TiltedSeamAudit", scope)
expected = {"TiltedSeamAudit." + suffix for suffix in
            ("explicit_claim", "explicit_sets", "explicit_sets_one_to_N", "explicit_integer_sets_one_to_N")}
if set(reports) != expected:
    raise ValueError("missing or unexpected independent interval theorem")
for name, axioms in reports.items():
    print(name, sorted(axioms))
print("Independent interval source sha256", sha256(scope).hexdigest())
print("Fresh project source modules", len(graph))
print("Project source axiom reports", sum(len(axiom_reports[m]) for m in graph))
print("Independent endpoint-scope axiom reports", len(reports))
print("Ordinary arithmetic verified for actual finite subsets of [0,N) and [1,N].")
