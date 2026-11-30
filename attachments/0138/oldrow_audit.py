"""Clean build of ShiftedOldRowFacts and its import closure, reusing the shared builder (args: work_dir source build lean deps)."""
import sys
work, source, build, lean, deps = sys.argv[1:6]
sys.argv = [sys.argv[0], source, build, lean, deps]
sys.path.insert(0, work)
from phase19_shifted_audit import axiom_reports, build_roots
graph = build_roots(["ShiftedOldRowFacts"])
print(f"closure: {len(graph)} project sources; {sum(map(len, axiom_reports.values()))} printed axiom checks")
for name, axioms in sorted(axiom_reports["ShiftedOldRowFacts"].items()):
    print(f"theorem {name}: {', '.join(sorted(axioms))}")
