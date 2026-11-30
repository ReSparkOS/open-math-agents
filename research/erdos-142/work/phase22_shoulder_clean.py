"""Clean build for the fixed shoulder improvement, using the pinned project audit."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module


graph = build_roots(["ShoulderHeadline"])
names = {"ShoulderArea.volume_witness", "ShoulderArea.improves_shifted_cut",
         "ShoulderArea.integer_lower_bound"}
assert set(axiom_reports["ShoulderArea"]) == names
assert set(axiom_reports["ShoulderHeadline"]) == {
    "ShoulderHeadline.coefficient_lt","ShoulderHeadline.explicit_integer_lower_bound"}
scope = r"""
import ShoulderHeadline
open Filter Real
namespace ShoulderScope
noncomputable section
private def exactArea : ℝ := 1042988404854256703818842053/3541662611424000000000000000
theorem bound (ε : ℝ) (he : 0<ε) :
  ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(2*sqrt (logb 2 (1/exactArea))+ε)*
    sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  ShoulderArea.integer_lower_bound ε he
theorem comparison :
  2*sqrt (logb 2 (1/exactArea)) <
    2*sqrt (logb 2 (1/(4823/18432+(43/768)*log (43/24)))) :=
  ShoulderArea.improves_shifted_cut
theorem rounded : ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-2.656091*sqrt (logb 2 N))
    ≤ (rothNumberNat N:ℝ) := ShoulderHeadline.explicit_integer_lower_bound
#print axioms bound
#print axioms comparison
#print axioms rounded
end
end ShoulderScope
"""
checked = compile_module("ShoulderScope",scope.encode())
assert set(checked) == {"ShoulderScope.bound","ShoulderScope.comparison","ShoulderScope.rounded"}
for module, declarations in (("ShoulderArea", axiom_reports["ShoulderArea"]),
                             ("ShoulderHeadline", axiom_reports["ShoulderHeadline"]),
                             ("ShoulderScope", checked)):
    for name, axioms in sorted(declarations.items()):
        print(f"{name}: {', '.join(sorted(axioms))}")
print(f"Clean transitive closure: {len(graph)} project modules; independent formula check passed.")
