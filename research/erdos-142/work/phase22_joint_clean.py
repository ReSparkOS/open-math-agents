"""Clean build for the quarter-edge improvement, using the pinned project audit."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module


graph = build_roots(["QuarterEdgeHeadline"])
names = {"QuarterEdgeArea.volume_witness", "QuarterEdgeArea.improves_shifted_cut",
         "QuarterEdgeArea.integer_lower_bound"}
assert set(axiom_reports["QuarterEdgeArea"]) == names
assert set(axiom_reports["QuarterEdgeHeadline"]) == {
    "QuarterEdgeHeadline.coefficient_lt","QuarterEdgeHeadline.explicit_integer_lower_bound",
    "QuarterEdgeHeadline.area_gt"}
scope = r"""
import QuarterEdgeHeadline
open Filter Real
namespace QuarterEdgeScope
noncomputable section
private def exactArea : ℝ := 68168724685422274879585541960747/230797771010019000000000000000000
theorem bound (ε : ℝ) (he : 0<ε) :
  ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(2*sqrt (logb 2 (1/exactArea))+ε)*
    sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  QuarterEdgeArea.integer_lower_bound ε he
theorem comparison :
  2*sqrt (logb 2 (1/exactArea)) <
    2*sqrt (logb 2 (1/(4823/18432+(43/768)*log (43/24)))) :=
  QuarterEdgeArea.improves_shifted_cut
theorem rounded : ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-2.652884*sqrt (logb 2 N))
    ≤ (rothNumberNat N:ℝ) := QuarterEdgeHeadline.explicit_integer_lower_bound
theorem concrete_area : (0.29536:ℝ) < exactArea := QuarterEdgeHeadline.area_gt
#print axioms concrete_area
#print axioms bound
#print axioms comparison
#print axioms rounded
end
end QuarterEdgeScope
"""
checked = compile_module("QuarterEdgeScope",scope.encode())
assert set(checked) == {"QuarterEdgeScope.bound","QuarterEdgeScope.comparison","QuarterEdgeScope.rounded","QuarterEdgeScope.concrete_area"}
for module, declarations in (("QuarterEdgeArea", axiom_reports["QuarterEdgeArea"]),
                             ("QuarterEdgeHeadline", axiom_reports["QuarterEdgeHeadline"]),
                             ("QuarterEdgeScope", checked)):
    for name, axioms in sorted(declarations.items()):
        print(f"{name}: {', '.join(sorted(axioms))}")
print(f"Clean transitive closure: {len(graph)} project modules; independent formula check passed.")
