import ShoulderTile
import PlanarTileIntegerBound
import ShiftedCutConstant
import RefinedTileArea

/-! A finite positively trimmed polygon witness for the strip with an exposed shoulder. -/
namespace ShoulderArea
open Set MeasureTheory ShoulderGeometry ShoulderTile
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered covered_measurable total inner_volume from RefinedTileArea
noncomputable section

def trim : ℝ := 1/100000000
def finiteTile (p : Pt) : Prop := tile trim trim (scorePatch trim trim) p

private def strips : List Strip := [
  Strip.mk (1/2) (125/192) (-1) (125/192) (-1) (221/192),
  Strip.mk (125/192) (1) (0) (0) (-1) (221/192),
  Strip.mk (195312503/300000000) (37/48) (-1) (345312503/300000000) (0) (1/2),
  Strip.mk (37/48) (1) (-1) (345312503/300000000) (-1) (61/48),
  Strip.mk (50000001/200000000) (13/48) (-2) (150000001/100000000) (0) (1),
  Strip.mk (13/48) (67/192) (-2) (150000001/100000000) (-1) (61/48),
  Strip.mk (67/192) (1/2) (-1) (345312503/300000000) (-1) (61/48),
  Strip.mk (299/384) (173/192) (-1) (491/384) (0) (1/2),
  Strip.mk (173/192) (1) (-1) (491/384) (-1) (269/192),
  Strip.mk (231250003/300000000) (151/192) (-1) (762500003/600000000) (-1/2) (85/96),
  Strip.mk (151/192) (1) (-1) (762500003/600000000) (-1) (491/384),
  Strip.mk (173/192) (29/32) (-1) (269/192) (0) (1/2),
  Strip.mk (29/32) (353/384) (-1) (269/192) (-1) (45/32),
  Strip.mk (353/384) (355/384) (-1) (269/192) (-2) (893/384),
  Strip.mk (107/384) (77/192) (-1) (491/384) (0) (1),
  Strip.mk (77/192) (1/2) (-1) (491/384) (-1) (269/192),
  Strip.mk (81250003/300000000) (55/192) (-1) (762500003/600000000) (-1/2) (109/96),
  Strip.mk (55/192) (1/2) (-1) (762500003/600000000) (-1) (491/384),
  Strip.mk (77/192) (13/32) (-1) (269/192) (0) (1),
  Strip.mk (13/32) (161/384) (-1) (269/192) (-1) (45/32),
  Strip.mk (161/384) (163/384) (-1) (269/192) (-2) (701/384),
  Strip.mk (451/960) (455218/911349) (-696217/1000000) (2247907/3000000) (-1) (173/192),
  Strip.mk (211/480) (451/960) (-130031/200000) (1091531/1500000) (-1) (173/192),
  Strip.mk (131/320) (211/480) (-592763/1000000) (1053737/1500000) (-1) (173/192),
  Strip.mk (91/240) (77/192) (-129999/250000) (4036487/6000000) (0) (1/2),
  Strip.mk (77/192) (131/320) (-129999/250000) (4036487/6000000) (-1) (173/192),
  Strip.mk (67/192) (91/240) (-425829/1000000) (1911319/3000000) (0) (1/2),
  Strip.mk (125/384) (67/192) (-144783/500000) (142103/240000) (0) (1/2),
  Strip.mk (75911/242886) (125/384) (-40481/250000) (825911/1500000) (0) (1/2),
  Strip.mk (77/192) (13/32) (-1) (173/192) (0) (1/2),
  Strip.mk (13/32) (161/384) (-1) (173/192) (-1) (29/32),
  Strip.mk (161/384) (163/384) (-1) (173/192) (-2) (509/384)]

def witness : Set Pt := covered false strips

private theorem valid : ∀ t ∈ strips, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num,by rintro x ⟨h₁,h₂⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 12000000 in
private theorem disjoint : strips.Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

theorem measurable_witness : MeasurableSet witness := covered_measurable .. 

theorem volume_witness : volume witness = ENNReal.ofReal (1042988404854256703818842053/3541662611424000000000000000) := by
  rw [witness,inner_volume strips valid disjoint]
  norm_num [strips,total,Strip.area,← ENNReal.ofReal_add]

private theorem tangent0 {a n : ℝ} (ha : a<11/24) (h : (260721/1000000)-(303783/1000000)*a<n) :
    (1+trim)*(25/96)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2753312630099/91134900000000))]

private theorem tangent1 {a n : ℝ} (ha : a<11/24) (h : (263553/1000000)-(69969/200000)*a<n) :
    (1+trim)*(25/96)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1902327553657/20990700000000))]

private theorem tangent2 {a n : ℝ} (ha : a<11/24) (h : (270553/1000000)-(407237/1000000)*a<n) :
    (1+trim)*(25/96)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(18453037940461/122171100000000))]

private theorem tangent3 {a n : ℝ} (ha : a<11/24) (h : (283833/1000000)-(120001/250000)*a<n) :
    (1+trim)*(25/96)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(5075083443127/24000200000000))]

private theorem tangent4 {a n : ℝ} (ha : a<11/24) (h : (306717/1000000)-(574171/1000000)*a<n) :
    (1+trim)*(25/96)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(15610354480421/57417100000000))]

private theorem tangent5 {a n : ℝ} (ha : a<11/24) (h : (352959/1000000)-(355217/500000)*a<n) :
    (1+trim)*(13/48)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(34689263159401/106565100000000))]

private theorem tangent6 {a n : ℝ} (ha : a<11/24) (h : (49703/125000)-(209519/250000)*a<n) :
    (1+trim)*(13/48)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(975302621893/2618987500000))]

private theorem weaker {a n : ℝ} (ha : a<11/24)
    (h : (1+trim)*(13/48)*(11/24+trim-a)<n*(11/24+trim-a/2)) :
    (1+trim)*(25/96)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  dsimp [trim] at *
  linarith

private theorem from_zero {p : Pt} (hw : unitOpen (2*p.1,2*p.2))
    (lo : 1/64<2*p.1+2*p.2-37/24) (hi : 2*p.1+2*p.2-37/24<13/48)
    (roof : 2*p.1+2*p.2-37/24<25/96 ∨
      2*p.1+2*p.2-37/24<25/96+(1-2*p.1)-29/192)
    (patch : scorePatch trim trim (2*p.1,2*p.2)) : finiteTile p := by
  right
  refine ⟨(2*p.1,2*p.2),0,0,⟨⟨hw,?_,hi,Or.inl lo,roof⟩,Or.inr (Or.inr ⟨rfl,rfl,patch⟩)⟩,?_⟩
  · dsimp [n,trim]; linarith
  · ext <;> simp [lift,RefinedRowGeometry.lift]

set_option maxHeartbeats 20000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent0 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent1 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent2 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent3 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent3 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent4 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent5 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨weaker (by linarith) ht,Or.inr ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent6 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨weaker (by linarith) ht,Or.inr ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent0 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent0 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent0 (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩

def area : ℝ := 1042988404854256703818842053/3541662611424000000000000000

theorem improves_shifted_cut : SevenCoefficient.coefficient area <
    SevenCoefficient.coefficient ShiftedCutConstant.theta := by
  apply SevenCoefficient.coefficient_lt_of_area_gt ShiftedCutConstant.theta_pos
    _ (by norm_num [area])
  have := ShiftedCutConstant.theta_bounds.2
  norm_num [area] at *
  linarith

theorem integer_lower_bound (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient area+ε)*
      Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨_,H,B,hH,hb,hg⟩ := admissible_scorePatch (ε:=trim) (η:=trim) (u:=trim) (t:=trim)
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
  apply PlanarTileIntegerBound.eventual_lower_bound (T:=fun p => p∈witness) (h:=H) (B:=B)
    measurable_witness (fun p hp => tile_unit _ (witness_subset hp)) hH
    (fun p hp => hb p (witness_subset hp))
    (fun x y z hx hy hz => hg x y z (witness_subset hx) (witness_subset hy) (witness_subset hz))
    (by norm_num [area]) (by norm_num [area]) ?_ ε hε
  change area ≤ volume.real witness
  rw [measureReal_def,volume_witness,ENNReal.toReal_ofReal (by norm_num)]
  rfl

#print axioms volume_witness
#print axioms improves_shifted_cut
#print axioms integer_lower_bound
end
end ShoulderArea
