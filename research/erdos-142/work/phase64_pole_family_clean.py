"""Rebuild the finite pole family from the existing pinned clean-build wrapper."""
from pathlib import Path
import sys
from phase19_shifted_audit import axiom_reports, build_roots, closure, compiled, compile_module

headline = "SeamPoleHeadline"
graph, files = closure([headline])
for directory in map(Path, sys.argv[4].split(":")):
    if any((directory / (module + ".olean")).is_file() for module in graph):
        raise ValueError("A project object was already on the Mathlib dependency path")
build_roots([headline])
if set(compiled)!=set(graph):
    raise ValueError("Incomplete transitive rebuild")
scope = """import SeamPoleHeadline
open Real Filter
theorem pole_family_integer_check : ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℤ,
    (∀ n ∈ A, 1 ≤ n ∧ n ≤ (N:ℤ)) ∧
    (∀ a ∈ A, ∀ m ∈ A, ∀ b ∈ A, a+b=2*m → a=m ∧ m=b) ∧
    (N:ℝ)*2^(-(2639735833346/1000000000000:ℝ)*sqrt (logb 2 N)) ≤ (A.card:ℝ) := by
  rw [show (2639735833346/1000000000000:ℝ) = 2.639735833346 by norm_num]
  exact SeamPoleHeadline.explicit_integer_sets_one_to_N
#print axioms pole_family_integer_check
""".encode("utf8")
reports=compile_module("PoleFamilyIntegerScope",scope)
if set(reports)!={"pole_family_integer_check"}:
    raise ValueError("Missing independent ordinary-integer type check")
for module,data in files.items():
    if (Path(sys.argv[1])/(module+".lean")).read_bytes()!=data:
        raise ValueError("Source changed during build: "+module)
print(f"PASS: {len(graph)} fresh modules, {sum(map(len,axiom_reports.values()))} axiom reports, "
      "plus the independent finite-integer statement.",flush=True)
