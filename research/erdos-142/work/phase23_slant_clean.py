"""Clean build for the paired-slant improvement, using the pinned project audit."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module


graph = build_roots(["SlantCutHeadline"])
names = {"SlantCutArea.volume_witness", "SlantCutArea.improves_shifted_cut",
         "SlantCutArea.integer_lower_bound"}
assert set(axiom_reports["SlantCutArea"]) == names
assert set(axiom_reports["SlantCutHeadline"]) == {
    "SlantCutHeadline.coefficient_lt","SlantCutHeadline.explicit_integer_lower_bound",
    "SlantCutHeadline.area_gt"}
scope = r"""
import SlantCutHeadline
open Filter Real
namespace SlantCutScope
noncomputable section
private def exactArea : ℝ := 17861847927463901029561156307448712867975723329817228437867/60292142505394371636713116003818109140992000000000000000000
theorem bound (ε : ℝ) (he : 0<ε) :
  ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(2*sqrt (logb 2 (1/exactArea))+ε)*
    sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  SlantCutArea.integer_lower_bound ε he
theorem comparison :
  2*sqrt (logb 2 (1/exactArea)) <
    2*sqrt (logb 2 (1/(4823/18432+(43/768)*log (43/24)))) :=
  SlantCutArea.improves_shifted_cut
theorem rounded : ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-2.6495952*sqrt (logb 2 N))
    ≤ (rothNumberNat N:ℝ) := SlantCutHeadline.explicit_integer_lower_bound
theorem concrete_area : (0.2962549:ℝ) < exactArea := SlantCutHeadline.area_gt
#print axioms concrete_area
#print axioms bound
#print axioms comparison
#print axioms rounded
end
end SlantCutScope
"""
checked = compile_module("SlantCutScope",scope.encode())
assert set(checked) == {"SlantCutScope.bound","SlantCutScope.comparison","SlantCutScope.rounded","SlantCutScope.concrete_area"}
for module, declarations in (("SlantCutArea", axiom_reports["SlantCutArea"]),
                             ("SlantCutHeadline", axiom_reports["SlantCutHeadline"]),
                             ("SlantCutScope", checked)):
    for name, axioms in sorted(declarations.items()):
        print(f"{name}: {', '.join(sorted(axioms))}")
print(f"Clean transitive closure: {len(graph)} project modules; independent formula check passed.")
