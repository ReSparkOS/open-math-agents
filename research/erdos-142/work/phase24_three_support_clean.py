"""Fresh Lean build and independent statement check of the three-support integer bound."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

graph = build_roots(["ThreeSupportHeadline"])
required = {
    "ThreeSupportWindow": "volume_witness",
    "ThreeSupportInner": "witness_subset",
    "ThreeSupportTile": "admissible_scorePatch",
    "ThreeSupportArea": "integer_lower_bound",
    "ThreeSupportHeadline": "explicit_integer_lower_bound",
}
for module, theorem in required.items():
    assert f"{module}.{theorem}" in axiom_reports[module]
scope = """
import ThreeSupportHeadline
open Real Filter
theorem three_support_integer_scope :
  ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(26495327/10000000)*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) := by
  convert ThreeSupportHeadline.explicit_integer_lower_bound using 1 <;> norm_num
#print axioms three_support_integer_scope
"""
checked = compile_module("ThreeSupportIntegerScope",scope.encode())
assert "three_support_integer_scope" in checked
print("Kernel reports",
      sum(len(axiom_reports[name]) for name in graph) + len(checked))
print("Fresh project modules",len(graph),"plus independent ordinary-integer theorem statement.")
print("Final theorem axioms:",", ".join(sorted(checked["three_support_integer_scope"])))

