"""Clean, pinned transitive build of the 358-cell ridge area certificate.

Invoke through phase19_check_shifted_cut.sh, which supplies the Lean paths,
the pinned Mathlib revision, and an initially empty build directory.
"""
import phase19_shifted_audit as audit

target='RidgeFootprintFine'
graph=audit.build_roots([target])
expected={
    'RidgeAreaFineWindow':'RidgeAreaFineWindow.volume_witness',
    target:'RidgeFootprintFine.witness_subset',
}
for module,name in expected.items():
    assert name in audit.axiom_reports[module],f'Missing checked output for {name}'
    print('Kernel axiom report',name,sorted(audit.axiom_reports[module][name]),flush=True)
print('Compiled',len(graph),'transitively required modules from their sources.',flush=True)
