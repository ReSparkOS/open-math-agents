import RefinedTileHeight

namespace SeamRelativeHeight
open Set
open RefinedRowGeometry (Pt ModRow)
open RefinedTileHeight (chord)
noncomputable section

def tag (A : Set Pt) (p : Pt) : ℤ := by classical exact if p∈A then 1 else 0
def twin (p : Pt) : Pt := (p.1,p.2-1/2)
def proj (A : Set Pt) (p : Pt) : Pt := (p.1,p.2-(tag A p:ℝ)/2)
def BoundedOn (h : Pt → ℝ) (S : Set Pt) (B : ℝ) := ∀ p∈S, 0≤h p ∧ h p≤B
def Good (h : Pt → ℝ) (S : Set Pt) :=
  ∀ a∈S, ∀ m∈S, ∀ b∈S, ModRow a m b → chord a b ≤ h a+h b-2*h m
def Relative (f : Pt → ℝ) (S A : Set Pt) :=
  ∀ a∈S, ∀ m∈S, ∀ b∈S, ModRow a m b →
    (if tag A a=tag A b then (0:ℝ) else 1) ≤ f a+f b-2*f m

private theorem projected_mem {W A : Set Pt} (twins : ∀ p∈A, twin p∈W)
    {p : Pt} (h : p∈W∪A) : proj A p∈W := by
  classical
  by_cases hp : p∈A
  · simpa [proj,tag,hp,twin] using twins p hp
  · have hw := h.resolve_right hp
    simpa [proj,tag,hp] using hw

private theorem projected_row {A : Set Pt} {a m b : Pt} (same : tag A a=tag A b)
    (h : ModRow a m b) : ModRow (proj A a) (proj A m) (proj A b) := by
  obtain ⟨k,l,hx,hy⟩ := h
  refine ⟨k,l-tag A a+tag A m,hx,?_⟩
  dsimp [proj]
  push_cast
  rw [←same]
  linarith only [hy]

private theorem projected_chord {A : Set Pt} {a b : Pt} (same : tag A a=tag A b) :
    chord (proj A a) (proj A b)=chord a b := by
  dsimp [chord,proj]
  rw [←same]
  ring

/-- For a separated new sheet whose vertical half-period twins are retained, bounded
extension is equivalent to a unit margin only on rows with exactly one new endpoint. -/
theorem bounded_extension_iff (W A : Set Pt) (h : Pt → ℝ) (B C δ : ℝ)
    (base : Good h W) (hb : BoundedOn h W B) (bpos : 0≤B) (cpos : 0≤C) (gap : 0<δ)
    (twins : ∀ p∈A, twin p∈W)
    (sep : ∀ a∈W∪A, ∀ b∈W∪A, tag A a≠tag A b → δ≤chord a b ∧ chord a b≤C) :
    (∃ H K, BoundedOn H (W∪A) K ∧ Good H (W∪A)) ↔
    (∃ F D, BoundedOn F (W∪A) D ∧ Relative F (W∪A) A) := by
  constructor
  · rintro ⟨H,K,bh,good⟩
    refine ⟨fun p => H p/δ,K/δ,?_,?_⟩
    · intro p hp
      exact ⟨div_nonneg (bh p hp).1 gap.le,div_le_div_of_nonneg_right (bh p hp).2 gap.le⟩
    · intro a ha m hm b hb' row
      have gh := good a ha m hm b hb' row
      have scale : (H a+H b-2*H m)/δ = H a/δ+H b/δ-2*(H m/δ) := by ring
      change _ ≤ H a/δ+H b/δ-2*(H m/δ)
      rw [←scale]
      by_cases same : tag A a=tag A b
      · rw [if_pos same]
        exact div_nonneg (le_trans (by unfold chord; positivity) gh) gap.le
      · rw [if_neg same,le_div_iff₀ gap,one_mul]
        exact (sep a ha b hb' same).1.trans gh
  · rintro ⟨F,D,bf,rel⟩
    let t := C+2*B
    have tn : 0≤t := by dsimp [t]; linarith only [bpos,cpos]
    let H (p : Pt) := h (proj A p)+t*F p
    refine ⟨H,B+t*D,?_,?_⟩
    · intro p hp
      have o := hb _ (projected_mem twins hp)
      have f := bf p hp
      exact ⟨add_nonneg o.1 (mul_nonneg tn f.1),
        add_le_add o.2 (mul_le_mul_of_nonneg_left f.2 tn)⟩
    · intro a ha m hm b hb' row
      have g := rel a ha m hm b hb' row
      have pa := projected_mem twins ha
      have pm := projected_mem twins hm
      have pb := projected_mem twins hb'
      dsimp [H]
      by_cases same : tag A a=tag A b
      · rw [if_pos same] at g
        have old := base _ pa _ pm _ pb (projected_row same row)
        rw [projected_chord same] at old
        linarith only [old,mul_nonneg tn g]
      · rw [if_neg same] at g
        have extra := mul_le_mul_of_nonneg_left g tn
        have hi := (sep a ha b hb' same).2
        dsimp [t] at extra ⊢
        linarith only [extra,hi,(hb _ pa).1,(hb _ pb).1,(hb _ pm).2]

#print axioms bounded_extension_iff
end
end SeamRelativeHeight
