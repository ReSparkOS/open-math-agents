"""Clean build for the fixed raised-strip improvement, using the pinned project audit."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module


graph = build_roots(["RaisedStripHeadline"])
names = {"RaisedStripArea.volume_witness", "RaisedStripArea.improves_shifted_cut",
         "RaisedStripArea.integer_lower_bound"}
assert set(axiom_reports["RaisedStripArea"]) == names
assert set(axiom_reports["RaisedStripHeadline"]) == {
    "RaisedStripHeadline.coefficient_lt","RaisedStripHeadline.explicit_integer_lower_bound"}
scope = r"""
import RaisedStripHeadline
open Filter Real
namespace RaisedStripScope
noncomputable section
private def exactArea : ℝ := 143620201448116436889630353/487975792824000000000000000
theorem bound (ε : ℝ) (he : 0<ε) :
  ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(2*sqrt (logb 2 (1/exactArea))+ε)*
    sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  RaisedStripArea.integer_lower_bound ε he
theorem comparison :
  2*sqrt (logb 2 (1/exactArea)) <
    2*sqrt (logb 2 (1/(4823/18432+(43/768)*log (43/24)))) :=
  RaisedStripArea.improves_shifted_cut
theorem rounded : ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-2.656728*sqrt (logb 2 N))
    ≤ (rothNumberNat N:ℝ) := RaisedStripHeadline.explicit_integer_lower_bound
#print axioms bound
#print axioms comparison
#print axioms rounded
end
end RaisedStripScope
"""
checked = compile_module("RaisedStripScope",scope.encode())
assert set(checked) == {"RaisedStripScope.bound","RaisedStripScope.comparison","RaisedStripScope.rounded"}
for module, declarations in (("RaisedStripArea", axiom_reports["RaisedStripArea"]),
                             ("RaisedStripHeadline", axiom_reports["RaisedStripHeadline"]),
                             ("RaisedStripScope", checked)):
    for name, axioms in sorted(declarations.items()):
        print(f"{name}: {', '.join(sorted(axioms))}")
print(f"Clean transitive closure: {len(graph)} project modules; independent formula check passed.")
