import ShiftedCutGeometry
import RefinedTileArea

/-! Area of the three old polygons and the two one-bit sheets at the shifted cut 245/192. -/
namespace ShiftedCutBaseArea
open Set MeasureTheory ShiftedCutGeometry
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered total inner_volume from RefinedTileArea
noncomputable section

def base (e η : ℝ) (p : Pt) : Prop :=
  P e p ∨ ∃ w, strip η w ∧ (p = lift w 1 0 ∨ p = lift w 0 1)

theorem base_iff (e η : ℝ) (p : Pt) :
    base e η p ↔ P e p ∨ strip η (2*p.1-1,2*p.2) ∨ strip η (2*p.1,2*p.2-1) := by
  constructor
  · rintro (hp | ⟨w,hw,rfl | rfl⟩)
    · exact Or.inl hp
    · right; left; convert hw using 1
      ext <;> simp [lift,RefinedRowGeometry.lift] <;> ring
    · right; right; convert hw using 1
      ext <;> simp [lift,RefinedRowGeometry.lift] <;> ring
  · rintro (hp | hw | hw)
    · exact Or.inl hp
    · right; refine ⟨_,hw,Or.inl ?_⟩; ext <;> simp [lift,RefinedRowGeometry.lift]
    · right; refine ⟨_,hw,Or.inr ?_⟩; ext <;> simp [lift,RefinedRowGeometry.lift]

theorem measurable_base (e η : ℝ) : MeasurableSet {p : Pt | base e η p} := by
  simp only [base_iff,P,ShiftedCutOld.P,ShiftedCutOld.oldCases,strip,unitOpen,
    RefinedRowGeometry.unitOpen,n,Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply MeasurableSet.union | apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> fun_prop

theorem disjoint_zero (e η : ℝ) :
    Disjoint {p : Pt | base e η p} {p | ∃ w, strip η w ∧ p=lift w 0 0} := by
  apply Set.disjoint_left.mpr
  rintro p (hp | ⟨w,hw,h | h⟩) ⟨v,hv,pv⟩
  · rcases hp.2.2 with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨_,h,_,_⟩ <;>
      rw [pv] at h <;> simp [lift,RefinedRowGeometry.lift] at h <;>
      linarith [hv.1.2.1,hv.1.2.2.2]
  all_goals
    rw [h] at pv
    have f := congrArg Prod.fst pv
    have g := congrArg Prod.snd pv
    simp [lift,RefinedRowGeometry.lift] at f g
    linarith [hw.1.1,hw.1.2.2.1,hv.1.2.1,hv.1.2.2.2]

private def strips (e η : ℝ) : List Strip := [
  Strip.mk (1/2) (125/192) (-1) (125/192) (-1) (221/192),
  Strip.mk (125/192) (1) (0) (0) (-1) (221/192),
  Strip.mk (125/192+e) (149/192) (-1) (221/192+e) (0) (1/2),
  Strip.mk (149/192) (1) (-1) (221/192+e) (-1) (245/192),
  Strip.mk (1/4+e/2) (53/192) (-2) (3/2+e) (0) (1),
  Strip.mk (53/192) (67/192) (-2) (3/2+e) (-1) (245/192),
  Strip.mk (67/192) (1/2) (-1) (221/192+e) (-1) (245/192),
  Strip.mk (149/192+η/2) (173/192) (-1) (245/192+η/2) (0) (1/2),
  Strip.mk (173/192) (1) (-1) (245/192+η/2) (-1) (269/192),
  Strip.mk (53/192+η/2) (77/192) (-1) (245/192+η/2) (0) (1),
  Strip.mk (77/192) (1/2) (-1) (245/192+η/2) (-1) (269/192)]

private theorem valid_strips {e η : ℝ} (hE : e<1/48)
    (hH : η<1/48) : ∀ t ∈ strips e η, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by dsimp; linarith,by rintro x ⟨hl,hr⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 1800000 in
private theorem disjoint_strips {e η : ℝ} (he : 0≤e) (hη : 0≤η) :
    (strips e η).Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

private theorem included {e η : ℝ} (he : 0≤e) (hη : 0≤η) :
    covered false (strips e η) ⊆ {p : Pt | base e η p} := by
  intro p h
  apply (base_iff e η p).mpr
  simp only [strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at *
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> repeat' first | apply And.intro | linarith
  · right; left; dsimp [strip,unitOpen,RefinedRowGeometry.unitOpen,n]
    repeat' first | apply And.intro | linarith
  · right; left; dsimp [strip,unitOpen,RefinedRowGeometry.unitOpen,n]
    repeat' first | apply And.intro | linarith
  · right; right; dsimp [strip,unitOpen,RefinedRowGeometry.unitOpen,n]
    repeat' first | apply And.intro | linarith
  · right; right; dsimp [strip,unitOpen,RefinedRowGeometry.unitOpen,n]
    repeat' first | apply And.intro | linarith

private def areaSum (ts : List Strip) : ℝ := (ts.map Strip.area).sum

private theorem areaSum_le (ts : List Strip) : ENNReal.ofReal (areaSum ts) ≤ total ts := by
  induction ts with
  | nil => simp [areaSum,total]
  | cons t ts ih =>
    change ENNReal.ofReal ((Strip.area t)+areaSum ts) ≤ ENNReal.ofReal (Strip.area t)+total ts
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

theorem volume_base_zero : ENNReal.ofReal (7159/24576) ≤ volume {p : Pt | base 0 0 p} := by
  calc
    _ = ENNReal.ofReal (areaSum (strips 0 0)) := by norm_num [areaSum,strips,Strip.area]
    _ ≤ total (strips 0 0) := areaSum_le _
    _ = volume (covered false (strips 0 0)) :=
      (inner_volume _ (valid_strips (by norm_num) (by norm_num))
        (disjoint_strips (by norm_num) (by norm_num))).symm
    _ ≤ _ := measure_mono (included (by norm_num) (by norm_num))

#print axioms volume_base_zero
#print axioms measurable_base
#print axioms disjoint_zero
end
end ShiftedCutBaseArea
