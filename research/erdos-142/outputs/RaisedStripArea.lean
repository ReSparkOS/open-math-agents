import RaisedStripTile
import PlanarTileIntegerBound
import ShiftedCutConstant
import RefinedTileArea

/-! A finite positively trimmed polygon witness for the raised-strip construction. -/
namespace RaisedStripArea
open Set MeasureTheory RaisedStripGeometry RaisedStripTile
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
  Strip.mk (149/192) (173/192) (-1) (245/192) (0) (1/2),
  Strip.mk (173/192) (1) (-1) (245/192) (-1) (269/192),
  Strip.mk (231250003/300000000) (25/32) (-1) (762500003/600000000) (-1/2) (85/96),
  Strip.mk (25/32) (1) (-1) (762500003/600000000) (-1) (245/192),
  Strip.mk (53/192) (77/192) (-1) (245/192) (0) (1),
  Strip.mk (77/192) (1/2) (-1) (245/192) (-1) (269/192),
  Strip.mk (81250003/300000000) (9/32) (-1) (762500003/600000000) (-1/2) (109/96),
  Strip.mk (9/32) (1/2) (-1) (762500003/600000000) (-1) (245/192),
  Strip.mk (269/576) (457996/917085) (-138861/200000) (2245129/3000000) (-1) (173/192),
  Strip.mk (125/288) (269/576) (-160747/250000) (217333/300000) (-1) (173/192),
  Strip.mk (77/192) (125/288) (-72197/125000) (417659/600000) (-1) (173/192),
  Strip.mk (53/144) (77/192) (-49239/100000) (992999/1500000) (0) (1/2),
  Strip.mk (193/576) (53/144) (-15143/40000) (3721223/6000000) (0) (1/2),
  Strip.mk (101681/332559) (193/576) (-110853/500000) (851681/1500000) (0) (1/2)]

def witness : Set Pt := covered false strips

private theorem valid : ∀ t ∈ strips, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num,by rintro x ⟨h₁,h₂⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 12000000 in
private theorem disjoint : strips.Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

theorem measurable_witness : MeasurableSet witness := covered_measurable .. 

theorem volume_witness : volume witness = ENNReal.ofReal (143620201448116436889630353/487975792824000000000000000) := by
  rw [witness,inner_volume strips valid disjoint]
  norm_num [strips,total,Strip.area,← ENNReal.ofReal_add]

private def above (a n : ℝ) : Prop :=
  (260781/1000000)-(61139/200000)*a<n ∨ (33029/125000)-(89253/250000)*a<n ∨ (136477/500000)-(52803/125000)*a<n ∨ (144971/500000)-(50761/100000)*a<n ∨ (160083/500000)-(24857/40000)*a<n ∨ (186101/500000)-(389147/500000)*a<n

private theorem score_of_above {a n : ℝ} (ha : a<11/24) (h : above a n) :
    (1+trim)*(25/96)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  rcases h with h|h|h|h|h|h
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(15513910953/470300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(5299475144893/53551800000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(10450700243011/63363600000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(586044595693/2538050000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(2213833543321/7457100000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(882507568267/2432168750000))]

private theorem from_zero {p : Pt} (hw : unitOpen (2*p.1,2*p.2))
    (lo : 1/96<2*p.1+2*p.2-37/24) (hi : 2*p.1+2*p.2-37/24<25/96)
    (ha : 1-2*p.1<11/24) (ht : above (1-2*p.1) (2*p.1+2*p.2-37/24)) : finiteTile p := by
  right
  refine ⟨(2*p.1,2*p.2),0,0,⟨⟨hw,?_,hi,Or.inl lo⟩,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
  · dsimp [n,trim]; linarith
  · exact score_of_above ha ht
  · ext <;> simp [lift,RefinedRowGeometry.lift]

set_option maxHeartbeats 8000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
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
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; linarith

def area : ℝ := 143620201448116436889630353/487975792824000000000000000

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
end RaisedStripArea
