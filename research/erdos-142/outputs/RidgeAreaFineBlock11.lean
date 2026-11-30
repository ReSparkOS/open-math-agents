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
def block11 : List Cell := [
Cell.mk (139/400) (557/1600) (-753892103/1000000000) (45878384519/62000000000) (0) (1/2),
Cell.mk (111/320) (139/400) (-375124343/500000000) (11449971789/15500000000) (0) (1/2),
Cell.mk (277/800) (111/320) (-746589267/1000000000) (11430296709/15500000000) (0) (1/2),
Cell.mk (553/1600) (277/800) (-92864219/125000000) (45642282753/62000000000) (0) (1/2),
Cell.mk (69/200) (553/1600) (-147844409/200000000) (11390793533/15500000000) (0) (1/2),
Cell.mk (551/1600) (69/200) (-735514053/1000000000) (2274193013/3100000000) (0) (1/2),
Cell.mk (11/32) (551/1600) (-365894839/500000000) (22702170119/31000000000) (0) (1/2),
Cell.mk (549/1600) (11/32) (-29121953/40000000) (5665576673/7750000000) (0) (1/2),
Cell.mk (137/400) (549/1600) (-144858279/200000000) (45244678799/62000000000) (0) (1/2),
Cell.mk (547/1600) (137/400) (-180129323/250000000) (4516453577/6200000000) (0) (1/2),
Cell.mk (273/800) (547/1600) (-143345283/200000000) (2254209173/3100000000) (0) (1/2),
Cell.mk (109/320) (273/800) (-356459333/500000000) (45003621063/62000000000) (0) (1/2),
Cell.mk (17/50) (109/320) (-88636743/125000000) (44922847773/62000000000) (0) (1/2),
Cell.mk (543/1600) (17/50) (-176313037/250000000) (44841862753/62000000000) (0) (1/2),
Cell.mk (271/800) (543/1600) (-701393177/1000000000) (44760665259/62000000000) (0) (1/2),
Cell.mk (541/1600) (271/800) (-697516927/1000000000) (44679254361/62000000000) (0) (1/2),
Cell.mk (27/80) (541/1600) (-1354733/1953125) (8919525863/12400000000) (0) (1/2),
Cell.mk (539/1600) (27/80) (-34485609/50000000) (44515789253/62000000000) (0) (1/2),
Cell.mk (5212999969/15500000000) (539/1600) (-171503017/250000000) (34717581/48437500) (0) (1/2),
Cell.mk (269/800) (5212999969/15500000000) (-47554237/125000000) (19033286453/31000000000) (0) (1/2),
Cell.mk (537/1600) (269/800) (-189697991/500000000) (7608988773/12400000000) (0) (1/2),
Cell.mk (67/200) (537/1600) (-75505919/200000000) (9501526681/15500000000) (0) (1/2),
Cell.mk (107/320) (67/200) (-46956847/125000000) (9491791689/15500000000) (0) (1/2),
Cell.mk (267/800) (107/320) (-186885737/500000000) (37928123589/62000000000) (0) (1/2)]
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000 in
theorem include11 {p : Pt} {c : Cell} (hc : c ∈ block11) (h : c.contains p) : finiteTile p := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score247 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score248 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score249 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score250 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score251 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score252 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score253 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score254 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score255 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score256 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score257 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score258 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score259 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score260 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score261 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score262 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score263 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score264 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score265 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score266 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score267 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score268 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score269 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score270 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]

end
end RidgeAreaFineBlocks
