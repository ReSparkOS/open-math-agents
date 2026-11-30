"""Rebuild both tilted-seam theorems from an empty project-module directory.

Run in the pinned Lake project using: bash path/to/phase19_check_shifted_cut.sh phase37_seams_clean.py
"""
from hashlib import sha256
from pathlib import Path
import os
import sys

if len(sys.argv)!=5 or any(Path(sys.argv[2]).iterdir()):
    raise ValueError("The check requires an empty build directory.")
from phase19_shifted_audit import axiom_reports, build_roots, closure, compile_module, compiled

families=("TiltedSeam","RisingSeam")
graphs={family:closure([family+"Headline"])[0] for family in families}
modules=set().union(*graphs.values())
for directory in map(Path,sys.argv[4].split(os.pathsep)):
    if any((directory/(module+".olean")).is_file() for module in modules):
        raise ValueError("Prebuilt project module on the dependency path")
built=build_roots([family+"Headline" for family in families])
assert set(compiled)==set(built)==modules
for family,stem in zip(families,("tilted","rising")):
    required={
        "Mass":["old_mass","new_mem","new_mass","total_mass"],
        "OldSum":["no_old_sum"],
        "Coefficient":["coefficient_bounds"],
        "Headline":["explicit_integer_lower_bound","explicit_integer_sets_one_to_N"],
    }
    for suffix,names in required.items():
        module=family+suffix
        for name in names:
            theorem=module+"."+name
            if theorem not in axiom_reports[module]:
                raise ValueError("Missing axiom check: "+theorem)
            print(theorem,sorted(axiom_reports[module][theorem]))
    for name in ("mixed_gain","old_new"):
        assert family+"Frame."+name in axiom_reports[family+"Return"]
    scope=Path(__file__).with_name("phase37_"+stem+"_interval_scope.lean").read_bytes()
    module=family+"Audit"
    reports=compile_module(module,scope)
    assert set(reports)=={module+"."+name for name in
        ("explicit_claim","explicit_sets","explicit_sets_one_to_N","explicit_integer_sets_one_to_N")}
    for name,axioms in reports.items(): print(name,sorted(axioms))
    print(family,"fresh source modules",len(graphs[family]),"project axiom reports",
          sum(len(axiom_reports[m]) for m in graphs[family]),"additional interval scope reports",len(reports))
    print(family,"independent interval scope SHA256",sha256(scope).hexdigest())
print("Shared rebuild total: all",len(modules),"project modules compiled from source.")

