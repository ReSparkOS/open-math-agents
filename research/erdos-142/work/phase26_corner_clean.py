"""Clean-build one or more triangle integer bounds and extract actual sets in [1,N].

Arguments: outputs empty_build_directory lean_binary mathlib_lean_path [CornerTriangle|CornerOptimal ...]
Omit the model names to build both. Shared imports compile only once.
"""
from pathlib import Path
import sys
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

models = sys.argv[5:] or ["CornerTriangle", "CornerOptimal"]
if any(m not in {"CornerTriangle", "CornerOptimal", "FlatCorner"} for m in models):
    raise ValueError("unknown model")
graph = build_roots([m+"Headline" for m in models])
reports = 0
for model in models:
    for component, theorem in (("Tile","admissible_scorePatch"),("Window","volume_witness"),
                               ("Inner","witness_subset"),("Coefficient","coefficient_bounds"),
                               ("Area","integer_lower_bound"),("Headline","explicit_integer_lower_bound")):
        module = model+component
        assert module+"."+theorem in axiom_reports[module]
    data = Path(__file__).with_name(model+"_integer_scope.lean").read_bytes()
    audit = model+"Audit"
    report = compile_module(audit, data)
    assert set(report) == {audit+"."+name for name in ("explicit_claim","explicit_sets","explicit_sets_one_to_N")}
    reports += len(report)
    for name, axioms in report.items():
        print(name, sorted(axioms))
print("Fresh modules",len(graph),"plus",len(models),"ordinary interval audit(s)")
print("Kernel axiom reports",sum(len(axiom_reports[m]) for m in graph)+reports)

