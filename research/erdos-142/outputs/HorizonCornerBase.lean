import RationalTrapezoidMass
import HorizonRidgeParameters

/-! An exact positive-trim inner window for the flat old wall. -/
namespace HorizonCornerBase
open RationalTrapezoidMass MeasureTheory
noncomputable section

def params : HorizonRidgeParameters.Data where
  L := 11/19
  δ := 149981/1900000
  e := 1/1000000000000
  Llo := by norm_num
  Lhi := by norm_num
  epos := by norm_num
  ehi := by norm_num
  δlo := by norm_num
  δhi := by norm_num


def cells : List Cell := [
  Cell.mk (1/2) (1099981/1900000) (-2) (2199981/1900000) (-1) (41/38),
  Cell.mk (1099981/1900000) (11/19) (-1) (11/19) (-1) (41/38),
  Cell.mk (11/19) (1) (0) (0) (-1) (41/38),
  Cell.mk (11000000000057/19000000000000) (6750000000019/9500000000000) (-1) (20500000000019/19000000000000) (0) (249999999999/500000000000),
  Cell.mk (6750000000019/9500000000000) (1) (-1) (20500000000019/19000000000000) (-1) (23/19),
  Cell.mk (5499999999981/19000000000000) (3999999999981/9500000000000) (-2) (1499999999999/1000000000000) (-1) (23/19),
  Cell.mk (3999999999981/9500000000000) (1/2) (-1) (20500000000019/19000000000000) (-1) (23/19),
  Cell.mk (3/4) (63/76) (-1) (46000000000019/38000000000000) (0) (1/2),
  Cell.mk (63/76) (1) (-1) (46000000000019/38000000000000) (-1) (101/76),
  Cell.mk (63/76) (17/19) (-1) (101/76) (0) (1/2),
  Cell.mk (17/19) (17749904999981/19000000000000) (-1) (101/76) (-1) (53/38),
  Cell.mk (17749904999981/19000000000000) (999994999999/1000000000000) (-1) (101/76) (-2) (44249904999981/19000000000000),
  Cell.mk (1/4) (54981/190000) (-2) (2999800000001/2000000000000) (0) (1),
  Cell.mk (54981/190000) (25/76) (-1) (46000000000019/38000000000000) (0) (1),
  Cell.mk (25/76) (1/2) (-1) (46000000000019/38000000000000) (-1) (101/76),
  Cell.mk (25/76) (15/38) (-1) (101/76) (0) (1),
  Cell.mk (15/38) (8249904999981/19000000000000) (-1) (101/76) (-1) (53/38),
  Cell.mk (8249904999981/19000000000000) (499994999999/1000000000000) (-1) (101/76) (-2) (34749904999981/19000000000000)]

def witness : Set (ℝ × ℝ) := window cells
def area : ℝ := 104720220676584250000000361/361000000000000000000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem separated : cells.Pairwise Cell.separated := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid : cells.all (fun c => decide c.valid) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem exactMass : mass cells = (104720220676584250000000361/361000000000000000000000000:ℚ) := by decide +kernel

theorem volume_witness : volume witness = ENNReal.ofReal area := by
  unfold witness
  rw [volume_window cells (fun c hc => of_decide_eq_true ((List.all_eq_true.mp valid) c hc)) separated,
    exactMass]
  norm_num [area]

theorem measurable_witness : MeasurableSet witness := measurable_window cells

open RefinedRowGeometry HorizonRidgeParameters
set_option maxHeartbeats 50000000 in
theorem witness_subset : HorizonCornerBase.witness ⊆ {p : RefinedRowGeometry.Pt | params.tile params.scorePatch p} := by
  intro p hp
  change params.tile params.scorePatch p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [HorizonCornerBase.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.V,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]



theorem base_half (p : ℝ × ℝ) (hp : p ∈ witness) : 1/2 < p.1 ∨ 1/2 < p.2 := by
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
            first | left; linarith | right; linarith

theorem base_notched (p : ℝ × ℝ) (hp : p ∈ witness) : 1/2 < p.1 ∨ p.1+p.2 ≤ 23/19 ∨ 2999800000001/2000000000000 ≤ 2*p.1+p.2 := by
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
end HorizonCornerBase
