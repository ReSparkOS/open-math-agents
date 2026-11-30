import RidgeAreaFineWindow
import RidgeAreaFineScores0
import RidgeAreaFineScores1
import RidgeAreaFineScores2
import RidgeAreaFineScores3
import RidgeAreaFineScores4
import RidgeAreaFineScores5
import RidgeAreaFineScores6
import RidgeAreaFineScores7

namespace RidgeAreaFineBlocks
open RationalTrapezoidMass RefinedRowGeometry RidgeAreaFineModel
noncomputable section
def block7 : List Cell := [
Cell.mk (651/1600) (163/400) (-1038764667/1000000000) (52511849769/62000000000) (-1) (111/124),
Cell.mk (13/32) (651/1600) (-10362969/10000000) (10489919461/12400000000) (-1) (111/124),
Cell.mk (649/1600) (13/32) (-516909809/500000000) (3274200049/3875000000) (-1) (111/124),
Cell.mk (81/200) (649/1600) (-257833193/250000000) (52324659741/62000000000) (-1) (111/124),
Cell.mk (647/1600) (81/200) (-1028836311/1000000000) (52261973649/62000000000) (-1) (111/124),
Cell.mk (323/800) (647/1600) (-256582547/250000000) (52199142043/62000000000) (-1) (111/124),
Cell.mk (129/320) (323/800) (-1023814351/1000000000) (13034041099/15500000000) (-1) (111/124),
Cell.mk (161/400) (129/320) (-1021288751/1000000000) (13018260053/15500000000) (-1) (111/124),
Cell.mk (643/1600) (161/400) (-1018753337/1000000000) (13002442241/15500000000) (-1) (111/124),
Cell.mk (321/800) (643/1600) (-1016208057/1000000000) (51946350187/62000000000) (-1) (111/124),
Cell.mk (641/1600) (321/800) (-506826431/500000000) (25941391677/31000000000) (-1) (111/124),
Cell.mk (2/5) (641/1600) (-505543849/500000000) (51819067907/62000000000) (-1) (111/124),
Cell.mk (639/1600) (2/5) (-201702503/200000000) (12938800853/15500000000) (-1) (111/124),
Cell.mk (319/800) (639/1600) (-50296363/50000000) (323069933/387500000) (-1) (111/124),
Cell.mk (637/1600) (319/800) (-25083297/25000000) (25813512523/31000000000) (-1) (111/124),
Cell.mk (159/400) (637/1600) (-1000726323/1000000000) (6445338769/7750000000) (-1) (111/124),
Cell.mk (127/320) (159/400) (-499055267/500000000) (51498244071/62000000000) (-1) (111/124),
Cell.mk (317/800) (127/320) (-497742231/500000000) (51433626307/62000000000) (-1) (111/124),
Cell.mk (633/1600) (317/800) (-992848051/1000000000) (51368856333/62000000000) (-1) (111/124),
Cell.mk (49/124) (633/1600) (-247635839/250000000) (12828079827/15500000000) (-1) (111/124),
Cell.mk (79/200) (49/124) (-494608357/500000000) (3204988147/3875000000) (0) (1/2),
Cell.mk (631/1600) (79/200) (-246885999/250000000) (51238857523/62000000000) (0) (1/2),
Cell.mk (63/160) (631/1600) (-492438121/500000000) (51173627633/62000000000) (0) (1/2),
Cell.mk (629/1600) (63/160) (-98219793/100000000) (51108243363/62000000000) (0) (1/2)]
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000 in
theorem include7 {p : Pt} {c : Cell} (hc : c ∈ block7) (h : c.contains p) : finiteTile p := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score151 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score152 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score153 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score154 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score155 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score156 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score157 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score158 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score159 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score160 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score161 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score162 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score163 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score164 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score165 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score166 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score167 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score168 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score169 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score170 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score171 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score172 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score173 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score174 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]

end
end RidgeAreaFineBlocks
