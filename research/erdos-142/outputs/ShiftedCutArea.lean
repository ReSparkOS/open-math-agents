import ShiftedCutTile
import RefinedTileArea

/-! A finite positively trimmed polygon witness at the shifted planar cut. -/
namespace ShiftedCutArea
open Set MeasureTheory ShiftedCutGeometry ShiftedCutTile
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered covered_measurable total inner_volume from RefinedTileArea
noncomputable section

def trim : ℝ := 1/1000000
def finiteTile (p : Pt) : Prop := tile trim trim (scorePatch trim trim) p

private def strips : List Strip := [
  Strip.mk (1/2) (125/192) (-1) (125/192) (-1) (221/192),
  Strip.mk (125/192) (1) (0) (0) (-1) (221/192),
  Strip.mk (244141/375000) (149/192) (-1) (431641/375000) (0) (1/2),
  Strip.mk (149/192) (1) (-1) (431641/375000) (-1) (245/192),
  Strip.mk (500001/2000000) (53/192) (-2) (1500001/1000000) (0) (1),
  Strip.mk (53/192) (67/192) (-2) (1500001/1000000) (-1) (245/192),
  Strip.mk (67/192) (1/2) (-1) (431641/375000) (-1) (245/192),
  Strip.mk (4656253/6000000) (173/192) (-1) (7656253/6000000) (0) (1/2),
  Strip.mk (173/192) (1) (-1) (7656253/6000000) (-1) (269/192),
  Strip.mk (1656253/6000000) (77/192) (-1) (7656253/6000000) (0) (1),
  Strip.mk (77/192) (1/2) (-1) (7656253/6000000) (-1) (269/192),
  Strip.mk (841/2000) (4967/10000) (-2/3) (29419/40000) (-1) (173/192),
  Strip.mk (1813/5000) (77/192) (-1/2) (79847/120000) (0) (1/2),
  Strip.mk (77/192) (841/2000) (-1/2) (79847/120000) (-1) (173/192),
  Strip.mk (2519/8000) (1813/5000) (-1/3) (14519/24000) (0) (1/2)]

def witness : Set Pt := covered false strips

private theorem valid : ∀ t ∈ strips, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num,by rintro x ⟨h₁,h₂⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 3000000 in
private theorem disjoint : strips.Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

theorem measurable_witness : MeasurableSet witness := covered_measurable .. 

theorem volume_witness : volume witness = ENNReal.ofReal (5295903606893/18000000000000) := by
  rw [witness,inner_volume strips valid disjoint]
  norm_num [strips,total,Strip.area,← ENNReal.ofReal_add]

private def above (a n : ℝ) : Prop :=
  1261/5000-a/3<n ∨ 2787/10000-a/2<n ∨ 649/2000-2*a/3<n

private theorem score_of_above {a n : ℝ} (ha : a<43/96) (hl : above a n) :
    (1+trim)*(1/4)*(43/96+trim-a)<n*(43/96+trim-a/2) := by
  have den : 0<43/96+trim-a/2 := by dsimp [trim]; linarith
  rcases hl with h|h|h
  · have hmul := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at hmul ⊢
    nlinarith only [hmul,sq_nonneg (a-(914603/12000000))]
  · have hmul := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at hmul ⊢
    nlinarith only [hmul,sq_nonneg (a-(1359703/6000000))]
  · have hmul := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at hmul ⊢
    nlinarith only [hmul,sq_nonneg (a-(1518203/4800000))]

private theorem from_zero {p : Pt} (hw : unitOpen (2*p.1,2*p.2))
    (lo : trim<2*p.1+2*p.2-149/96) (hi : 2*p.1+2*p.2-149/96<1/4)
    (ha : 1-2*p.1<43/96) (ht : above (1-2*p.1) (2*p.1+2*p.2-149/96)) : finiteTile p := by
  right
  refine ⟨(2*p.1,2*p.2),0,0,⟨⟨hw,lo,hi⟩,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
  · exact score_of_above ha ht
  · ext <;> simp [lift,RefinedRowGeometry.lift]

set_option maxHeartbeats 2000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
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
    · dsimp [strip,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; right; linarith

theorem finite_witness :
    volume witness = ENNReal.ofReal (5295903606893/18000000000000) ∧
    MeasurableSet witness ∧ ∃ (H : Pt → ℝ) (B : ℝ), Measurable H ∧
      (∀ p ∈ witness, 0≤H p ∧ H p≤B) ∧
      ∀ x y z, x ∈ witness → y ∈ witness → z ∈ witness → ModRow x y z →
        RefinedTileHeight.chord x z ≤ H x+H z-2*H y := by
  obtain ⟨_,H,B,hH,hb,hg⟩ := admissible_scorePatch (ε:=trim) (η:=trim) (u:=trim) (t:=trim)
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
    (by norm_num [trim]) (by norm_num [trim])
  exact ⟨volume_witness,measurable_witness,H,B,hH,
    fun p hp => hb p (witness_subset hp),
    fun x y z hx hy hz => hg x y z (witness_subset hx) (witness_subset hy) (witness_subset hz)⟩

#print axioms finite_witness
end
end ShiftedCutArea
