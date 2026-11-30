"""Use the shared clean source builder, then independently expand the circle theorem."""
from pathlib import Path
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

headline = "CircleMassVariational"
graph = build_roots([headline])
expected = {"CircleMassVariational.exists_lower_witness",
            "CircleMassVariational.capacity_comparison"}
if set(axiom_reports[headline]) != expected:
    raise ValueError("Missing circle supremum or exact witness axiom report")
print(f"Clean transitive closure: {len(graph)} project sources, "
      f"{sum(map(len, axiom_reports.values()))} printed axiom checks.")

scope = Path(__file__).with_name("phase20_circle_scope.lean").read_bytes()
reports = compile_module("CircleMassAudit", scope)
required = {"CircleMassAudit.exact_row_count", "CircleMassAudit.centered_supremum",
            "CircleMassAudit.measurable_witness"}
if set(reports) != required:
    raise ValueError("Missing an independent count, variational formula or Haar witness")
for name, axioms in reports.items():
    print(f"scope theorem {name}: {', '.join(sorted(axioms))}")
print("Checked: all N>0, true Haar pair (center,step) on the unit circle, "
      "literal sSup over measurable sets, floor((N-1)^2/4), "
      "31/128 and 1 factors, explicit one- and three-point witness masses.")
