"""Rebuild the ridge claim and check what it states about integer progressions.

Arguments: outputs, an existing empty build directory, Lean binary, Mathlib LEAN_PATH.
Run on a system with the pinned Lean and Mathlib already available.
"""
from pathlib import Path
import sys

if len(sys.argv)!=5 or any(Path(sys.argv[2]).iterdir()):
    raise ValueError(__doc__)
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

graph=build_roots(["RidgeHeadline"])
expected={
    "RidgeCoefficient":"RidgeCoefficient.coefficient_lt",
    "RidgeAreaWindow":"RidgeAreaWindow.volume_witness",
    "RidgeFootprint":"RidgeFootprint.witness_subset",
    "RidgeTile":"RidgeParameters.Data.admissible_scorePatch",
    "RidgeHeadline":"RidgeHeadline.explicit_integer_lower_bound",
}
for module,theorem in expected.items():
    assert theorem in axiom_reports[module],(module,theorem)
audit=Path(__file__).with_name("phase30_ridge_scope.lean").read_bytes()
reports=compile_module("RidgeAudit",audit)
assert set(reports)=={"RidgeAudit."+s for s in ["explicit_claim","explicit_sets","explicit_sets_one_to_N"]}
for name,axioms in reports.items():
    print(name,sorted(axioms))
print("Fresh source modules",len(graph))
print("Source axiom reports",sum(len(axiom_reports[m]) for m in graph))
print("Additional integer-interval scope reports",len(reports))

