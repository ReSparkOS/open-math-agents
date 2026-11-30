"""Rebuild both fixed-tile obstructions from the same physical definitions."""
from phase19_shifted_audit import axiom_reports, build_roots

roots = ["FlatZeroExtensionBound", "FlatZeroForbiddenArea"]
graph = build_roots(roots)
claims = {"FlatZeroForbiddenArea": "certified_area", "FlatZeroExtensionBound": "area_bound",
          "FlatZeroOrderedHeight": "impossible", "FlatZeroCycleRegion":"no_height",
          "FlatZeroCycleArea":"volume_region", "FlatZeroFloorGap":"physical_area"}
for module, theorem in claims.items():
    assert module+"."+theorem in axiom_reports[module]
print("Fresh modules",len(graph))
print("Kernel axiom reports",sum(len(axiom_reports[m]) for m in graph))

