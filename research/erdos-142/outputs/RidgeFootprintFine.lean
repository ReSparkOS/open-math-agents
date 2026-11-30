import RidgeAreaFineBlock0
import RidgeAreaFineBlock1
import RidgeAreaFineBlock2
import RidgeAreaFineBlock3
import RidgeAreaFineBlock4
import RidgeAreaFineBlock5
import RidgeAreaFineBlock6
import RidgeAreaFineBlock7
import RidgeAreaFineBlock8
import RidgeAreaFineBlock9
import RidgeAreaFineBlock10
import RidgeAreaFineBlock11
import RidgeAreaFineBlock12
import RidgeAreaFineBlock13
import RidgeAreaFineBlock14
namespace RidgeFootprintFine
open RidgeAreaFineBlocks RationalTrapezoidMass RefinedRowGeometry RidgeAreaFineModel
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000 in
theorem witness_subset : RidgeAreaFineWindow.witness ⊆ {p : Pt | finiteTile p} := by
  intro p hp
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  change c ∈ (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14) at hc
  simp only [List.mem_append] at hc
  repeat' first
    | exact include0 hc h
    | exact include1 hc h
    | exact include2 hc h
    | exact include3 hc h
    | exact include4 hc h
    | exact include5 hc h
    | exact include6 hc h
    | exact include7 hc h
    | exact include8 hc h
    | exact include9 hc h
    | exact include10 hc h
    | exact include11 hc h
    | exact include12 hc h
    | exact include13 hc h
    | exact include14 hc h
    | rcases hc with hc | hc
#print axioms witness_subset
end
end RidgeFootprintFine
