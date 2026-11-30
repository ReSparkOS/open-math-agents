"""Clean build for the optimized-corner improvement, using the pinned project audit."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module


graph = build_roots(["OptimizedCornerHeadline"])
names = {"OptimizedCornerArea.volume_witness", "OptimizedCornerArea.improves_shifted_cut",
         "OptimizedCornerArea.integer_lower_bound"}
assert set(axiom_reports["OptimizedCornerArea"]) == names
assert set(axiom_reports["OptimizedCornerHeadline"]) == {
    "OptimizedCornerHeadline.coefficient_lt","OptimizedCornerHeadline.explicit_integer_lower_bound",
    "OptimizedCornerHeadline.improves_preceding_limit"}
scope = r"""
import OptimizedCornerHeadline
open Filter Real
namespace OptimizedCornerScope
noncomputable section
private def exactArea : ℝ := 109060340218101369990355473501035693/370513931025438720000000000000000000
theorem bound (ε : ℝ) (he : 0<ε) :
  ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(2*sqrt (logb 2 (1/exactArea))+ε)*
    sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  OptimizedCornerArea.integer_lower_bound ε he
theorem comparison :
  2*sqrt (logb 2 (1/exactArea)) <
    2*sqrt (logb 2 (1/(4823/18432+(43/768)*log (43/24)))) :=
  OptimizedCornerArea.improves_shifted_cut
theorem rounded : ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-2.656616*sqrt (logb 2 N))
    ≤ (rothNumberNat N:ℝ) := OptimizedCornerHeadline.explicit_integer_lower_bound
theorem prior_limit : (7/24-3/8192-(1/96)^2/4 +
    (2*(11/24)*(25/96)*log (44/25)-2*(11/24)*(19/96)+(3/2)*(19/96)^2)/4:ℝ) <
    exactArea := OptimizedCornerHeadline.improves_preceding_limit
#print axioms prior_limit
#print axioms bound
#print axioms comparison
#print axioms rounded
end
end OptimizedCornerScope
"""
checked = compile_module("OptimizedCornerScope",scope.encode())
assert set(checked) == {"OptimizedCornerScope.bound","OptimizedCornerScope.comparison","OptimizedCornerScope.rounded","OptimizedCornerScope.prior_limit"}
for module, declarations in (("OptimizedCornerArea", axiom_reports["OptimizedCornerArea"]),
                             ("OptimizedCornerHeadline", axiom_reports["OptimizedCornerHeadline"]),
                             ("OptimizedCornerScope", checked)):
    for name, axioms in sorted(declarations.items()):
        print(f"{name}: {', '.join(sorted(axioms))}")
print(f"Clean transitive closure: {len(graph)} project modules; independent formula check passed.")
