import json
from pathlib import Path

src=Path('outputs/seam_physical_midpoint_core.json')
rows=json.loads(src.read_text())
out=['import SeamMidpointCore', '', 'namespace SeamMidpointCore',
     '/-- Exact finite modular midpoint circuit for the proposed G11 centre. -/',
     'def circuit : Array Node := #[']
out.extend('  ⟨'+','.join(map(str,row))+'⟩'+(',' if i+1<len(rows) else ']')
           for i,row in enumerate(rows))
out.extend(['','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
            'private theorem checked : ∀ i : Fin circuit.size, valid circuit i=true := by decide +kernel',
            '', 'theorem no_height_on_translated_centre (d : RefinedRowGeometry.Pt)',
            '    (hx : |d.1|≤(1/100000:ℝ)) (hy : |d.2|≤(1/100000:ℝ))',
            '    (H : RefinedRowGeometry.Pt → ℝ) :',
            '    ¬SeamRelativeHeight.Good H (SeamPoleMass.witness ∪ {centre d}) := by',
            '  apply exclude circuit (by decide +kernel) checked d _ _ H',
            '  · simpa [eps] using hx','  · simpa [eps] using hy','',
            '#print axioms no_height_on_translated_centre','end SeamMidpointCore'])
Path('outputs/SeamCentreExclusion.lean').write_text('\n'.join(out)+'\n', encoding='utf-8')
