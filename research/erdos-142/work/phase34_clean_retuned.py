"""Check the exact retuned coefficient and ordinary integer set statement.

Use with an empty build directory and the LEAN_PATH of the pinned Mathlib checkout.
"""
from pathlib import Path
import sys

if len(sys.argv) != 5 or any(Path(sys.argv[2]).iterdir()):
    raise ValueError("expected: outputs empty-build-directory lean mathlib-LEAN_PATH")
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

headline = "RetunedRidgeHeadline"
graph = build_roots([headline])
for module, theorem in (
        ("RidgeTile", "RidgeParameters.Data.admissible_scorePatch"),
        ("RetunedRidgeBase", "RetunedRidgeBase.volume_witness"),
        ("RetunedRidgeBase", "RetunedRidgeBase.witness_subset"),
        ("RetunedRidgeCoefficient", "RetunedRidgeCoefficient.coefficient_lt"),
        (headline, headline+".total_mass"), (headline, headline+".explicit_integer_lower_bound")):
    assert theorem in axiom_reports[module]
    print(theorem, sorted(axiom_reports[module][theorem]))
scope = Path(__file__).with_name("phase34_retuned_interval_scope.lean").read_bytes()
reports = compile_module("RetunedRidgeAudit",scope)
assert {s.rsplit(".",1)[-1] for s in reports} == {"explicit_claim","explicit_sets","explicit_sets_one_to_N"}
for name, axioms in reports.items():
    print(name,sorted(axioms))
print("Fresh source modules",len(graph))
print("Source axiom reports",sum(len(axiom_reports[m]) for m in graph))
print("Additional checks of the ordinary integer interval",len(reports))
