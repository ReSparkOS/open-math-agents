"""Clean source and interval audit of the two-layer Horizon lower bound.

From the pinned Lake project run
    bash path/to/work/phase19_check_shifted_cut.sh phase37_horizon_gate_clean.py
The numerical bracket alone needs only Python: phase37_horizon_gate_clean.py --coefficient
"""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import os
import sys


def log_enclosure(x, terms=64):
    """Enclose log(x), x>1, via the odd power series and geometric tail."""
    u = (x - 1) / (x + 1)
    assert 0 < u < 1
    lower = 2 * sum(u ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * u ** (2 * terms + 1) / ((2 * terms + 1) * (1 - u**2))
    return lower, lower + tail


def check_coefficient():
    theta = Fraction("0.2989257505675837")
    left = Fraction("2.6398037150075009")
    right = Fraction("2.6398037150075010")
    num_lo, num_hi = log_enclosure(1 / theta)
    den_lo, den_hi = log_enclosure(Fraction(2))
    assert left**2 < 4 * num_lo / den_hi
    assert 4 * num_hi / den_lo < right**2
    print("Independent rational bracket: 2.6398037150075009 "
          "< 2 sqrt(log_2(1/0.2989257505675837)) < 2.6398037150075010", flush=True)


check_coefficient()
if sys.argv[1:] == ["--coefficient"]:
    sys.exit(0)
if len(sys.argv) != 5 or any(Path(sys.argv[2]).iterdir()):
    raise ValueError("Expected source directory, empty build directory, Lean, Mathlib LEAN_PATH")

from phase19_shifted_audit import axiom_reports, build_roots, closure, compile_module, compiled

headline = "HorizonGateHeadline"
initial_graph, _ = closure([headline])
# These published dependencies also belong to the new headline. Build them first,
# while retaining the requirement to verify its complete final import closure.
fixed = ["HorizonCornerHeadline", "IteratedConvexPatch", "HorizonSeamOldSum",
         "HorizonSeamReturn", "HorizonSeamMass"]
assert set(fixed) <= set(initial_graph)
graph = initial_graph
for directory in map(Path, sys.argv[4].split(os.pathsep)):
    for module in graph:
        if (directory / (module + ".olean")).is_file():
            raise ValueError("Prebuilt project module on the dependency path: " + module)
build_roots(fixed)
graph, files = closure([headline])
if set(graph) != set(initial_graph):
    raise ValueError("The headline import closure changed; start a new clean audit")
built = build_roots([headline])
if set(compiled) != set(built) or set(compiled) != set(graph):
    raise ValueError("Freshly compiled sources differ from the transitive headline closure")

required = {
    "HorizonCornerMass": ("old_mem", "new_mem", "total_mass"),
    "HorizonSeamMass": ("old_mass", "new_mem", "new_mass", "total_mass"),
    "HorizonSeamOldSum": ("no_old_sum",),
    "HorizonGateMass": ("old_mem", "new_mem", "new_mass", "total_mass"),
    "HorizonGateCoefficient": ("coefficient_bounds",),
    headline: ("geometry", "explicit_integer_lower_bound", "explicit_integer_sets_one_to_N"),
}
for module, names in required.items():
    for name in names:
        theorem = module + "." + name
        if theorem not in axiom_reports[module]:
            raise ValueError("Missing required axiom report: " + theorem)
        print(theorem, sorted(axiom_reports[module][theorem]))

for name in ("mixed_gain", "old_new"):
    theorem = "HorizonGateFrame." + name
    assert theorem in axiom_reports["HorizonGateReturn"]
    print(theorem, sorted(axiom_reports["HorizonGateReturn"][theorem]))

scope = Path(__file__).with_name("phase37_horizon_gate_interval_scope.lean").read_bytes()
audit = "HorizonGateAudit"
scope_reports = compile_module(audit, scope)
expected = ("explicit_claim", "explicit_sets", "explicit_sets_one_to_N",
            "explicit_integer_sets_one_to_N")
if set(scope_reports) != {audit + "." + name for name in expected}:
    raise ValueError("Missing independent interval or ordinary integer midpoint theorem")
for name, axioms in scope_reports.items():
    print(name, sorted(axioms))

# Recheck byte for byte once the independent scope itself has compiled.
for module, data in files.items():
    if (Path(sys.argv[1]) / (module + ".lean")).read_bytes() != data:
        raise ValueError("Project source changed during the audit: " + module)
manifest = "".join(sha256(files[m]).hexdigest() + "  " + m + ".lean\n" for m in sorted(files))
print("Fresh source modules", len(graph), "project axiom reports",
      sum(len(axiom_reports[module]) for module in graph),
      "additional interval scope reports", len(scope_reports))
print("Sorted source manifest SHA256", sha256(manifest.encode("ascii")).hexdigest())
print("Headline SHA256", sha256(files[headline]).hexdigest())
print("Independent interval source SHA256", sha256(scope).hexdigest())
print("Ordinary midpoint identity verified for finite integer subsets of [1,N] "
      "for every sufficiently large N.")
