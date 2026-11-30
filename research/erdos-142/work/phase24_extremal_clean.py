"""Independently spell out the overlap theorem and build all used project sources afresh."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

graph = build_roots(["TernaryEightExtremizer", "RobustSaturatedOverlaps"])
scope = """
import TernaryEightExtremizer
import RobustSaturatedOverlaps
open RobustSaturatedOverlaps
theorem maximum_shift_scope {A : Finset ℤ} {N : ℕ}
    (free : ThreeAPFree (A:Set ℤ)) (box : ∀ x ∈ A, 0 ≤ x ∧ x < N)
    (exactSize : A.card = rothNumberNat N) {d : ℤ} (dp : 0 < d) :
    ∃ t ∈ ([d, 5*d, 25*d] : List ℤ), 169*(A.filter (fun x => x+t ∈ A)).card ≤ 82*A.card := by
  rcases max_overlap_gap free box exactSize dp with h|h|h
  · exact ⟨d, by simp, h⟩
  · exact ⟨5*d, by simp, h⟩
  · exact ⟨25*d, by simp, h⟩
#print axioms maximum_shift_scope
"""
reports = compile_module("MaximumShiftScope", scope.encode())
assert "maximum_shift_scope" in reports
assert "TernaryEightExtremizer.eight_ratio" in axiom_reports["TernaryEightExtremizer"]
print("Project modules:", len(graph))
print("Axiom reports including independent scope:",sum(map(len,axiom_reports.values()))+len(reports))
print("Maximum overlap theorem axioms:", sorted(reports["maximum_shift_scope"]))

