import RationalTrapezoidMass
import JointRidgeParameters

/-! An exact positive-trim inner window for the flat old wall. -/
namespace JointCornerBase
open RationalTrapezoidMass MeasureTheory
noncomputable section

def params : JointRidgeParameters.Data where
  L := 153/265
  δ := 35/702
  e := 1/1000000000000
  Llo := by norm_num
  Lhi := by norm_num
  epos := by norm_num
  ehi := by norm_num
  δlo := by norm_num
  δhi := by norm_num


def cells : List Cell := [
  Cell.mk (1/2) (193/351) (-2) (104848/93015) (-1) (571/530),
  Cell.mk (193/351) (153/265) (-1) (153/265) (-1) (571/530),
  Cell.mk (153/265) (1) (0) (0) (-1) (571/530),
  Cell.mk (30600000000159/53000000000000) (18850000000053/26500000000000) (-1) (57100000000053/53000000000000) (0) (249999999999/500000000000),
  Cell.mk (18850000000053/26500000000000) (1) (-1) (57100000000053/53000000000000) (-1) (321/265),
  Cell.mk (15299999999947/53000000000000) (11199999999947/26500000000000) (-2) (1499999999999/1000000000000) (-1) (321/265),
  Cell.mk (11199999999947/26500000000000) (1/2) (-1) (57100000000053/53000000000000) (-1) (321/265),
  Cell.mk (3/4) (877/1060) (-1) (128400000000053/106000000000000) (0) (1/2),
  Cell.mk (877/1060) (1) (-1) (128400000000053/106000000000000) (-1) (1407/1060),
  Cell.mk (877/1060) (237/265) (-1) (1407/1060) (0) (1/2),
  Cell.mk (237/265) (17101149999981397/18603000000000000) (-1) (1407/1060) (-1) (739/530),
  Cell.mk (17101149999981397/18603000000000000) (18347199999981397/18603000000000000) (-1) (1407/1060) (-2) (43040049999981397/18603000000000000),
  Cell.mk (1/4) (369/1460) (-2) (11328900000003869/7738000000000000) (0) (1),
  Cell.mk (369/1460) (347/1060) (-1) (128400000000053/106000000000000) (0) (1),
  Cell.mk (347/1060) (1/2) (-1) (128400000000053/106000000000000) (-1) (1407/1060),
  Cell.mk (347/1060) (209/530) (-1) (1407/1060) (0) (1),
  Cell.mk (209/530) (7799649999981397/18603000000000000) (-1) (1407/1060) (-1) (739/530),
  Cell.mk (7799649999981397/18603000000000000) (9045699999981397/18603000000000000) (-1) (1407/1060) (-2) (33738549999981397/18603000000000000)]

def witness : Set (ℝ × ℝ) := window cells
def area : ℝ := 536239915130002727700845694215604361/1844215604361000000000000000000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem separated : cells.Pairwise Cell.separated := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid : cells.all (fun c => decide c.valid) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem exactMass : mass cells = (536239915130002727700845694215604361/1844215604361000000000000000000000000:ℚ) := by decide +kernel

theorem volume_witness : volume witness = ENNReal.ofReal area := by
  unfold witness
  rw [volume_window cells (fun c hc => of_decide_eq_true ((List.all_eq_true.mp valid) c hc)) separated,
    exactMass]
  norm_num [area]

theorem measurable_witness : MeasurableSet witness := measurable_window cells

open RefinedRowGeometry JointRidgeParameters
set_option maxHeartbeats 50000000 in
theorem witness_subset : JointCornerBase.witness ⊆ {p : RefinedRowGeometry.Pt | params.tile params.scorePatch p} := by
  intro p hp
  change params.tile params.scorePatch p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [JointCornerBase.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,JointRidgeParameters.Data.T,JointRidgeParameters.Data.start,JointRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]



theorem base_half (p : ℝ × ℝ) (hp : p ∈ witness) : 1/2 < p.1 ∨ 1/2 < p.2 := by
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
            first | left; linarith | right; linarith

theorem base_notched (p : ℝ × ℝ) (hp : p ∈ witness) : 1/2 < p.1 ∨ p.1+p.2 ≤ 321/265 ∨ 11328900000003869/7738000000000000 ≤ 2*p.1+p.2 := by
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
            first | left; linarith | right; left; linarith | right; right; linarith

#print axioms witness_subset
#print axioms volume_witness
end
end JointCornerBase
