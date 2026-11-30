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
def block0 : List Cell := [
Cell.mk (1/2) (273/500) (-2) (17463/15500) (-1) (67/62),
Cell.mk (273/500) (18/31) (-1) (18/31) (-1) (67/62),
Cell.mk (18/31) (1) (0) (0) (-1) (67/62),
Cell.mk (18000000093/31000000000) (11000000031/15500000000) (-1) (33500000031/31000000000) (0) (249999999/500000000),
Cell.mk (11000000031/15500000000) (1) (-1) (33500000031/31000000000) (-1) (75/62),
Cell.mk (8999999969/31000000000) (6499999969/15500000000) (-2) (1499999999/1000000000) (-1) (75/62),
Cell.mk (6499999969/15500000000) (1/2) (-1) (33500000031/31000000000) (-1) (75/62),
Cell.mk (3/4) (103/124) (-1) (75000000031/62000000000) (0) (1/2),
Cell.mk (103/124) (1) (-1) (75000000031/62000000000) (-1) (165/124),
Cell.mk (103/124) (111/124) (-1) (165/124) (0) (1/2),
Cell.mk (111/124) (28462999969/31000000000) (-1) (165/124) (-1) (173/124),
Cell.mk (28462999969/31000000000) (30462999969/31000000000) (-1) (165/124) (-2) (71712999969/31000000000),
Cell.mk (1/4) (41/124) (-1) (75000000031/62000000000) (0) (1),
Cell.mk (41/124) (1/2) (-1) (75000000031/62000000000) (-1) (165/124),
Cell.mk (41/124) (49/124) (-1) (165/124) (0) (1),
Cell.mk (49/124) (12962999969/31000000000) (-1) (165/124) (-1) (173/124),
Cell.mk (12962999969/31000000000) (14962999969/31000000000) (-1) (165/124) (-2) (56212999969/31000000000),
Cell.mk (799/1600) (3232644193/6465290622) (-395721119/500000000) (22517355807/31000000000) (-1) (103/124),
Cell.mk (399/800) (799/1600) (-790992291/1000000000) (45020780679/62000000000) (-1) (103/124),
Cell.mk (797/1600) (399/800) (-395270443/500000000) (45006822123/62000000000) (-1) (103/124),
Cell.mk (199/400) (797/1600) (-790088017/1000000000) (22496417911/31000000000) (-1) (103/124),
Cell.mk (159/320) (199/400) (-394816839/500000000) (8995764349/12400000000) (-1) (103/124),
Cell.mk (397/800) (159/320) (-789177863/1000000000) (44964779799/62000000000) (-1) (103/124),
Cell.mk (793/1600) (397/800) (-197180141/250000000) (2247535493/3100000000) (-1) (103/124)]
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000 in
theorem include0 {p : Pt} {c : Cell} (hc : c ∈ block0) (h : c.contains p) : finiteTile p := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved]) <;> repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score0 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score1 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score2 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score3 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score4 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score5 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> repeat' first | apply And.intro | linarith
    · apply score6 <;> dsimp [RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]

end
end RidgeAreaFineBlocks
