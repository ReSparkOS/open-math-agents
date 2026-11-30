"""Clean builds of the modular alphabets and product theorem, including the earlier specialization."""
from phase19_shifted_audit import axiom_reports, build_roots, compile_module

build_roots(["ThreeSupportInner", "FiniteHeightConcentration","FiniteHeightRounding",
             "PlanarFiniteAlphabet", "ShiftedCutAlphabet"])
graph=build_roots(["ThreeSupportFiniteGroups","ShiftedCutAlphabet"])
scope="""
import ThreeSupportFiniteGroups
open ThreeSupportFiniteGroups
theorem finite_group_cap_scope (m k : ℕ) [NeZero m] (odd : Odd m) :
  ∃ S : Finset (Fin k → ZMod m × ZMod m),
    ThreeAPFree (S : Set (Fin k → ZMod m × ZMod m)) ∧
    (⌈(m:ℝ)^2*ThreeSupportWindow.area⌉₊)^k ≤
    (k*2^(⌈(m:ℝ)^2*ThreeSupportWindow.area⌉₊)+1)*S.card :=
  product_lower_bound m k odd
theorem finite_group_sqrt_scope (m k : ℕ) [NeZero m] (odd : Odd m) :
  ∃ S : Finset (Fin k → ZMod m × ZMod m),
    ThreeAPFree (S : Set (Fin k → ZMod m × ZMod m)) ∧
    3*(letters m)^k ≤ 4*(2*(2^(letters m)*(k.sqrt+1))+1)*S.card :=
  concentrated_product m k (k.sqrt+1) odd (Nat.succ_pos _) (Nat.lt_succ_sqrt' k).le
#print axioms finite_group_cap_scope
#print axioms finite_group_sqrt_scope
"""
reports=compile_module("FiniteGroupCapScope",scope.encode())
assert "finite_group_cap_scope" in reports
assert "finite_group_sqrt_scope" in reports
print("Project modules",len(axiom_reports),"axiom reports",sum(map(len,axiom_reports.values()))+len(reports))
print("Ordinary finite-product scope:",sorted(reports["finite_group_cap_scope"]))

