import SeamRelativeHeight

namespace SeamRelativeHeight
open Set
open RefinedRowGeometry (Pt ModRow)
open RefinedTileHeight (chord)
noncomputable section

theorem equal_on_fibre (h : Pt → ℝ) {W : Set Pt} (base : Good h W) {p u : Pt}
    (hp : p∈W) (hu : u∈W) (row : ModRow p u p) : h p=h u := by
  obtain ⟨k,l,x,y⟩ := row
  have rev : ModRow u p u := ⟨-k,-l,by push_cast; linarith only [x],
    by push_cast; linarith only [y]⟩
  have a := base _ hp _ hu _ hp ⟨k,l,x,y⟩
  have b := base _ hu _ hp _ hu rev
  simp only [chord,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add] at a b
  linarith only [a,b]

/-- An old row on the same three doubled fibres can pay the chord on a new row. -/
theorem old_representatives (W : Set Pt) (h : Pt → ℝ) (base : Good h W)
    (a m b a' m' b' : Pt) (ha : a∈W) (hm : m∈W) (hb : b∈W)
    (ha' : a'∈W) (hm' : m'∈W) (hb' : b'∈W)
    (ar : ModRow a a' a) (mr : ModRow m m' m) (br : ModRow b b' b)
    (old : ModRow a' m' b') (L c : ℝ) (Lp : 0≤L) (cost : c≤L*chord a' b') :
    c≤L*(h a+h b-2*h m) := by
  rw [equal_on_fibre h base ha ha' ar,equal_on_fibre h base hm hm' mr,
    equal_on_fibre h base hb hb' br]
  exact cost.trans (mul_le_mul_of_nonneg_left (base _ ha' _ hm' _ hb' old) Lp)

def Residual (F : Pt → ℝ) (S : Set Pt) (hard : Pt → Pt → Pt → Prop) : Prop := by
  classical
  exact ∀ a∈S, ∀ m∈S, ∀ b∈S, ModRow a m b →
    (if hard a m b then (1:ℝ) else 0) ≤ F a+F b-2*F m

/-- Remove every charge already paid by a bounded baseline, also on mixed rows. -/
theorem residual_iff (S : Set Pt) (old : Pt → ℝ) (B C δ : ℝ) (hB : 0≤B)
    (hC : 0≤C) (gap : 0<δ) (baseline : BoundedOn old S B)
    (hard : Pt → Pt → Pt → Prop)
    (paid : ∀ a∈S, ∀ m∈S, ∀ b∈S, ModRow a m b → ¬hard a m b →
      chord a b≤old a+old b-2*old m)
    (separated : ∀ a∈S, ∀ m∈S, ∀ b∈S, ModRow a m b → hard a m b →
      δ≤chord a b ∧ chord a b≤C) :
    (∃ H K, BoundedOn H S K ∧ Good H S) ↔
      (∃ F D, BoundedOn F S D ∧ Residual F S hard) := by
  classical
  constructor
  · rintro ⟨H,K,bh,gh⟩
    refine ⟨fun p => H p/δ,K/δ,fun p hp =>
      ⟨div_nonneg (bh p hp).1 gap.le,div_le_div_of_nonneg_right (bh p hp).2 gap.le⟩,?_⟩
    intro a ha m hm b hb row
    change _ ≤ H a/δ+H b/δ-2*(H m/δ)
    have eq : H a/δ+H b/δ-2*(H m/δ)=(H a+H b-2*H m)/δ := by ring
    rw [eq]
    have g := gh a ha m hm b hb row
    by_cases cond : hard a m b
    · rw [if_pos cond,le_div_iff₀ gap,one_mul]
      exact (separated a ha m hm b hb row cond).1.trans g
    · rw [if_neg cond]
      exact div_nonneg (le_trans (by unfold chord; positivity) g) gap.le
  · rintro ⟨F,D,bf,rf⟩
    let t := C+2*B
    have ht : 0≤t := by dsimp [t]; linarith only [hB,hC]
    refine ⟨fun p => old p+t*F p,B+t*D,fun p hp => ⟨add_nonneg (baseline p hp).1
      (mul_nonneg ht (bf p hp).1),add_le_add (baseline p hp).2
        (mul_le_mul_of_nonneg_left (bf p hp).2 ht)⟩,?_⟩
    intro a ha m hm b hb row
    have r := rf a ha m hm b hb row
    dsimp
    by_cases cond : hard a m b
    · rw [if_pos cond] at r
      have inc := mul_le_mul_of_nonneg_left r ht
      have bound := (separated a ha m hm b hb row cond).2
      dsimp [t] at inc ⊢
      linarith only [inc,bound,(baseline a ha).1,(baseline b hb).1,(baseline m hm).2]
    · rw [if_neg cond] at r
      linarith only [mul_nonneg ht r,paid a ha m hm b hb row cond]

#print axioms equal_on_fibre
#print axioms old_representatives
#print axioms residual_iff
end
end SeamRelativeHeight
