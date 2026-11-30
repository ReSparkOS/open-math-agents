"""Rebuild the actual lower-corner integer proof and extract ordinary interval witnesses."""
from pathlib import Path
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

graph=build_roots(["CornerTradeHeadline"])
expected={"CornerTradeWindow":"volume_witness","CornerTradeInner":"witness_subset",
          "CornerTradeTile":"admissible_scorePatch","CornerTradeCoefficient":"coefficient_bounds",
          "CornerTradeHeadline":"explicit_integer_lower_bound"}
for module, theorem in expected.items():
    assert f"{module}.{theorem}" in axiom_reports[module]
local=Path(__file__).with_name("phase25_corner_integer_scope.lean").read_bytes()
report=compile_module("CornerTradeAudit",local)
assert set(report)=={"CornerTradeAudit.explicit_claim","CornerTradeAudit.explicit_sets",
                     "CornerTradeAudit.explicit_sets_one_to_N"}
print("Fresh modules",len(graph),"plus ordinary interval scope")
print("Kernel axiom reports",sum(len(axiom_reports[m]) for m in graph)+len(report))
for name,axioms in report.items():
    print(name,sorted(axioms))

