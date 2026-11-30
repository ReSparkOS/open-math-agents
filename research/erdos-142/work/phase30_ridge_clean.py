"""Rebuild the ridge claim and check what it states about integer progressions.

Arguments: outputs, an existing empty build directory, Lean binary, Mathlib LEAN_PATH,
and optionally 'fine' for the 358-cell theorem.
Run on a system with the pinned Lean and Mathlib already available.
"""
from pathlib import Path
import sys

variant=sys.argv[5:]
if len(sys.argv)<5 or variant not in ([],['fine']) or any(Path(sys.argv[2]).iterdir()):
    raise ValueError(__doc__)
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

headline='RidgeFineHeadline' if variant else 'RidgeHeadline'
coefficient='RidgeFineCoefficient' if variant else 'RidgeCoefficient'
window='RidgeAreaFineWindow' if variant else 'RidgeAreaWindow'
footprint='RidgeFootprintFine' if variant else 'RidgeFootprint'
graph=build_roots([headline])
expected={
    coefficient:coefficient+'.coefficient_lt',
    window:window+'.volume_witness',
    footprint:footprint+'.witness_subset',
    "RidgeTile":"RidgeParameters.Data.admissible_scorePatch",
    headline:headline+'.explicit_integer_lower_bound',
}
for module,theorem in expected.items():
    assert theorem in axiom_reports[module],(module,theorem)
scope='phase30_ridge_fine_scope.lean' if variant else 'phase30_ridge_scope.lean'
audit=Path(__file__).with_name(scope).read_bytes()
module='RidgeFineAudit' if variant else 'RidgeAudit'
reports=compile_module(module,audit)
assert set(reports)=={module+'.'+s for s in ["explicit_claim","explicit_sets","explicit_sets_one_to_N"]}
for name,axioms in reports.items():
    print(name,sorted(axioms))
print("Fresh source modules",len(graph))
print("Source axiom reports",sum(len(axiom_reports[m]) for m in graph))
print("Additional integer-interval scope reports",len(reports))

