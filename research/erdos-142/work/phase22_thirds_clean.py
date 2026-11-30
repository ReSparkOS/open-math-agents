"""Clean build for the thirds-cut improvement, using the pinned project audit."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module


graph = build_roots(["ThirdsCutHeadline"])
names = {"ThirdsCutArea.volume_witness", "ThirdsCutArea.improves_shifted_cut",
         "ThirdsCutArea.integer_lower_bound"}
assert set(axiom_reports["ThirdsCutArea"]) == names
assert set(axiom_reports["ThirdsCutHeadline"]) == {
    "ThirdsCutHeadline.coefficient_lt","ThirdsCutHeadline.explicit_integer_lower_bound",
    "ThirdsCutHeadline.area_gt"}
scope = r"""
import ThirdsCutHeadline
open Filter Real
namespace ThirdsCutScope
noncomputable section
private def exactArea : ℝ := 1010575185645300989548748477863/3411677048878630000000000000000
theorem bound (ε : ℝ) (he : 0<ε) :
  ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(2*sqrt (logb 2 (1/exactArea))+ε)*
    sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  ThirdsCutArea.integer_lower_bound ε he
theorem comparison :
  2*sqrt (logb 2 (1/exactArea)) <
    2*sqrt (logb 2 (1/(4823/18432+(43/768)*log (43/24)))) :=
  ThirdsCutArea.improves_shifted_cut
theorem rounded : ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-2.649759*sqrt (logb 2 N))
    ≤ (rothNumberNat N:ℝ) := ThirdsCutHeadline.explicit_integer_lower_bound
theorem concrete_area : (0.29621:ℝ) < exactArea := ThirdsCutHeadline.area_gt
#print axioms concrete_area
#print axioms bound
#print axioms comparison
#print axioms rounded
end
end ThirdsCutScope
"""
checked = compile_module("ThirdsCutScope",scope.encode())
assert set(checked) == {"ThirdsCutScope.bound","ThirdsCutScope.comparison","ThirdsCutScope.rounded","ThirdsCutScope.concrete_area"}
for module, declarations in (("ThirdsCutArea", axiom_reports["ThirdsCutArea"]),
                             ("ThirdsCutHeadline", axiom_reports["ThirdsCutHeadline"]),
                             ("ThirdsCutScope", checked)):
    for name, axioms in sorted(declarations.items()):
        print(f"{name}: {', '.join(sorted(axioms))}")
print(f"Clean transitive closure: {len(graph)} project modules; independent formula check passed.")
