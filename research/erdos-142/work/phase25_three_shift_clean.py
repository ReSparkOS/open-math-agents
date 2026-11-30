"""Rebuild the stronger maximum-overlap theorem with an independently written conclusion."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

graph = build_roots(["ThreeShiftPacking"])
scope = """
import ThreeShiftPacking
open RobustSaturatedOverlaps
theorem strong_maximum_shift_scope {A : Finset ℤ} {N : ℕ}
    (free : ThreeAPFree (A:Set ℤ)) (box : ∀ x ∈ A, 0 ≤ x ∧ x < N)
    (exactSize : A.card = rothNumberNat N) {d : ℤ} (dp : 0 < d) :
    ∃ t ∈ ([d, 5*d, 25*d] : List ℤ), 52*(A.filter (fun x => x+t ∈ A)).card ≤ 25*A.card := by
  have h := ThreeShiftPacking.maximizer_overlap free box exactSize dp
  by_cases h0 : 52*(lower A d).card ≤ 25*A.card
  · exact ⟨d, by simp, h0⟩
  by_cases h1 : 52*(lower A (5*d)).card ≤ 25*A.card
  · exact ⟨5*d, by simp, h1⟩
  exact ⟨25*d, by simp, by change 52*(lower A (25*d)).card ≤ 25*A.card; omega⟩
#print axioms strong_maximum_shift_scope
"""
reports=compile_module("StrongMaximumShiftScope",scope.encode())
assert "strong_maximum_shift_scope" in reports
print("Fresh project modules:",len(graph))
print("Axiom reports, including independent scope:",sum(map(len,axiom_reports.values()))+len(reports))
print("Scope axioms:",sorted(reports["strong_maximum_shift_scope"]))

