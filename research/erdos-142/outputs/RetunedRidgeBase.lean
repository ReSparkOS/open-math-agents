import RationalTrapezoidMass
import RidgeParameters

/-! An exact positive-trim inner window for the flat old wall. -/
namespace RetunedRidgeBase
open RationalTrapezoidMass MeasureTheory
noncomputable section

def params : RidgeParameters.Data where
  L := 371/639
  δ := 18/391
  e := 1/1000000000000
  Llo := by norm_num
  Lhi := by norm_num
  epos := by norm_num
  ehi := by norm_num
  δlo := by norm_num
  δhi := by norm_num


def cells : List Cell := [
  Cell.mk (1/2) (427/782) (-2) (562975/499698) (-1) (1381/1278),
  Cell.mk (427/782) (371/639) (-1) (371/639) (-1) (1381/1278),
  Cell.mk (371/639) (1) (0) (0) (-1) (1381/1278),
  Cell.mk (371000000001917/639000000000000) (226750000000639/319500000000000) (-1) (690500000000639/639000000000000) (0) (249999999999/500000000000),
  Cell.mk (226750000000639/319500000000000) (1) (-1) (690500000000639/639000000000000) (-1) (773/639),
  Cell.mk (185499999999361/639000000000000) (133999999999361/319500000000000) (-2) (1499999999999/1000000000000) (-1) (773/639),
  Cell.mk (133999999999361/319500000000000) (1/2) (-1) (690500000000639/639000000000000) (-1) (773/639),
  Cell.mk (3/4) (2123/2556) (-1) (1546000000000639/1278000000000000) (0) (1/2),
  Cell.mk (2123/2556) (1) (-1) (1546000000000639/1278000000000000) (-1) (3401/2556),
  Cell.mk (2123/2556) (572/639) (-1) (3401/2556) (0) (1/2),
  Cell.mk (572/639) (229402999999750151/249849000000000000) (-1) (3401/2556) (-1) (1783/1278),
  Cell.mk (229402999999750151/249849000000000000) (245531749999750151/249849000000000000) (-1) (3401/2556) (-2) (577979499999750151/249849000000000000),
  Cell.mk (1/4) (845/2556) (-1) (1546000000000639/1278000000000000) (0) (1),
  Cell.mk (845/2556) (1/2) (-1) (1546000000000639/1278000000000000) (-1) (3401/2556),
  Cell.mk (845/2556) (505/1278) (-1) (3401/2556) (0) (1),
  Cell.mk (505/1278) (104478499999750151/249849000000000000) (-1) (3401/2556) (-1) (1783/1278),
  Cell.mk (104478499999750151/249849000000000000) (120607249999750151/249849000000000000) (-1) (3401/2556) (-2) (453054999999750151/249849000000000000)]

def witness : Set (ℝ × ℝ) := window cells
def area : ℝ := 6051030993229020866554770808174267/20808174267000000000000000000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem separated : cells.Pairwise Cell.separated := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid : cells.all (fun c => decide c.valid) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem exactMass : mass cells = (6051030993229020866554770808174267/20808174267000000000000000000000000:ℚ) := by decide +kernel

theorem volume_witness : volume witness = ENNReal.ofReal area := by
  unfold witness
  rw [volume_window cells (fun c hc => of_decide_eq_true ((List.all_eq_true.mp valid) c hc)) separated,
    exactMass]
  norm_num [area]

theorem measurable_witness : MeasurableSet witness := measurable_window cells

open RefinedRowGeometry RidgeParameters
set_option maxHeartbeats 50000000 in
theorem witness_subset : RetunedRidgeBase.witness ⊆ {p : RefinedRowGeometry.Pt | params.tile params.scorePatch p} := by
  intro p hp
  change params.tile params.scorePatch p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [RetunedRidgeBase.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params]) <;> repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,params] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]



theorem base_half (p : ℝ × ℝ) (hp : p ∈ witness) : 1/2 < p.1 ∨ 1/2 < p.2 := by
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
            first | left; linarith | right; linarith

#print axioms witness_subset
#print axioms volume_witness
end
end RetunedRidgeBase
