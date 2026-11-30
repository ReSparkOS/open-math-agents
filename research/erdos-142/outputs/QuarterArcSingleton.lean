import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-! A pointwise, three-row saturated-circle obstruction for weak Jensen. -/
namespace QuarterArcSingleton
open Set
noncomputable section

def Row (x y z : ℝ) : Prop := ∃ k : ℤ, x+z=2*y+4*k

private theorem below_ends {H : ℝ→ℝ} (h : StrictConvexOn ℝ (Ioo 0 1) H)
    {a x b : ℝ} (a0 : 0<a) (ax : a<x) (xb : x<b) (b1 : b<1) :
    H x < max (H a) (H b) := by
  have ab := ax.trans xb
  have seg : x ∈ openSegment ℝ a b := by rw [openSegment_eq_Ioo ab]; exact ⟨ax,xb⟩
  obtain ⟨s,t,hs,ht,st,rfl⟩ := seg
  have conv := h.2 (show a∈Ioo 0 1 from ⟨a0,ab.trans b1⟩)
    (show b∈Ioo 0 1 from ⟨a0.trans ab,b1⟩) ab.ne hs ht st
  have l := mul_le_mul_of_nonneg_left (le_max_left (H a) (H b)) hs.le
  have r := mul_le_mul_of_nonneg_left (le_max_right (H a) (H b)) ht.le
  simp only [smul_eq_mul] at *
  apply conv.trans_le
  calc s*H a+t*H b ≤ s*max (H a) (H b)+t*max (H a) (H b) := add_le_add l r
       _ = _ := by rw [←add_mul,st,one_mul]

/-- On the circle of circumference four, the two old open arcs (0,1) and (2,3)
exclude every interior point of either intervening gap, even as a singleton. -/
theorem no_single_gap {S : ℝ→Prop} {H : ℝ→ℝ}
    (old : ∀ u, 0<u → u<1 → S u ∧ S (u+2))
    (weak : ∀ x y z, S x → S y → S z → Row x y z → 2*H y≤H x+H z)
    (conv : StrictConvexOn ℝ (Ioo 0 1) H)
    {v e : ℝ} (v0 : 0<v) (v1 : v<1) (which : e=v+1 ∨ e=v+3) : ¬ S e := by
  intro se
  have tie (u : ℝ) (u0 : 0<u) (u1 : u<1) : H (u+2)=H u := by
    obtain ⟨o,p⟩:=old u u0 u1
    have one := weak u (u+2) u o p o ⟨-1,by push_cast; ring⟩
    have two := weak (u+2) u (u+2) p o p ⟨1,by push_cast; ring⟩
    linarith only [one,two]
  obtain ⟨ov,pv⟩:=old v v0 v1
  have erow : Row v e (v+2) := by
    rcases which with rfl|rfl
    · exact ⟨0,by push_cast; ring⟩
    · exact ⟨-1,by push_cast; ring⟩
  have base := weak v e (v+2) ov se pv erow
  rw [tie v v0 v1] at base
  let d := min v (1-v)/8
  have dp : 0<d := div_pos (lt_min v0 (by linarith)) (by norm_num)
  have dv : 3*d<v := by dsimp [d]; linarith only [min_le_left v (1-v),v0]
  have dc : 3*d<1-v := by dsimp [d]; linarith only [min_le_right v (1-v),v1]
  let l := 1-v+2*d
  let r := 1-v-2*d
  have l0 : d<l := by dsimp [l]; linarith
  have l1 : l<1-d := by dsimp [l]; linarith
  have r0 : d<r := by dsimp [r]; linarith
  have r1 : r<1-d := by dsimp [r]; linarith
  have d1 : 1-d<1 := by linarith
  have db : d<1-d := l0.trans l1
  have sd := (old d dp (db.trans d1)).1
  have sb := (old (1-d) (dp.trans db) d1).1
  have ol:=old l (dp.trans l0) (l1.trans d1)
  have orr:=old r (dp.trans r0) (r1.trans d1)
  have left : 2*H d ≤ H e+H l := by
    rcases which with he|he
    · have z:=weak e d (l+2) se sd ol.2 ⟨1,by rw [he]; dsimp [l]; push_cast; ring⟩
      rwa [tie l (dp.trans l0) (l1.trans d1)] at z
    · exact weak e d l se sd ol.1 ⟨1,by rw [he]; dsimp [l]; push_cast; ring⟩
  have right : 2*H (1-d) ≤ H e+H r := by
    rcases which with he|he
    · exact weak e (1-d) r se sb orr.1 ⟨0,by rw [he]; dsimp [r]; push_cast; ring⟩
    · have z:=weak e (1-d) (r+2) se sb orr.2 ⟨1,by rw [he]; dsimp [r]; push_cast; ring⟩
      rwa [tie r (dp.trans r0) (r1.trans d1)] at z
  have hv:=below_ends conv dp (show d<v by linarith) (show v<1-d by linarith) d1
  have hl:=below_ends conv dp l0 l1 d1
  have hr:=below_ends conv dp r0 r1 d1
  rcases le_total (H d) (H (1-d)) with order|order
  · simp only [max_eq_right order] at hv hl hr
    linarith only [hv,hr,base,right]
  · simp only [max_eq_left order] at hv hl hr
    linarith only [hv,hl,base,left]

#print axioms no_single_gap
end
end QuarterArcSingleton
