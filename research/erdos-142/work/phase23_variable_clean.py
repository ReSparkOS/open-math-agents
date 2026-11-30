"""Clean build for the variable-cut improvement, using the pinned project audit."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module


graph = build_roots(["VariableCutHeadline"])
names = {"VariableCutArea.volume_witness", "VariableCutArea.improves_shifted_cut",
         "VariableCutArea.integer_lower_bound"}
assert set(axiom_reports["VariableCutArea"]) == names
assert set(axiom_reports["VariableCutHeadline"]) == {
    "VariableCutHeadline.coefficient_lt","VariableCutHeadline.explicit_integer_lower_bound",
    "VariableCutHeadline.area_gt"}
scope = r"""
import VariableCutHeadline
open Filter Real
namespace VariableCutScope
noncomputable section
private def exactArea : ℝ := 731406180719663307115605995189047/2468936004617046720000000000000000
theorem bound (ε : ℝ) (he : 0<ε) :
  ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(2*sqrt (logb 2 (1/exactArea))+ε)*
    sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  VariableCutArea.integer_lower_bound ε he
theorem comparison :
  2*sqrt (logb 2 (1/exactArea)) <
    2*sqrt (logb 2 (1/(4823/18432+(43/768)*log (43/24)))) :=
  VariableCutArea.improves_shifted_cut
theorem rounded : ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-2.6496375*sqrt (logb 2 N))
    ≤ (rothNumberNat N:ℝ) := VariableCutHeadline.explicit_integer_lower_bound
theorem concrete_area : (0.2962434:ℝ) < exactArea := VariableCutHeadline.area_gt
#print axioms concrete_area
#print axioms bound
#print axioms comparison
#print axioms rounded
end
end VariableCutScope
"""
checked = compile_module("VariableCutScope",scope.encode())
assert set(checked) == {"VariableCutScope.bound","VariableCutScope.comparison","VariableCutScope.rounded","VariableCutScope.concrete_area"}
for module, declarations in (("VariableCutArea", axiom_reports["VariableCutArea"]),
                             ("VariableCutHeadline", axiom_reports["VariableCutHeadline"]),
                             ("VariableCutScope", checked)):
    for name, axioms in sorted(declarations.items()):
        print(f"{name}: {', '.join(sorted(axioms))}")
print(f"Clean transitive closure: {len(graph)} project modules; independent formula check passed.")
