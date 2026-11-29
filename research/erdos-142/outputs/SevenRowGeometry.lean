import RefinedRowGeometry
import NarrowLayerGluing

/-! The seventh physical polygon extends the 00 tag on the same doubled
trapezoid. The middle tag does not affect a modular-row constraint. -/
namespace SevenRowGeometry
open RefinedRowGeometry

noncomputable def b (w : Pt) : ℝ := 1-w.2

def patch (w : Pt) : Prop :=
  9/50<a w ∧ a w<121/400 ∧ 0<b w ∧ b w<143/2000-a w/5 ∧
    b w<121/1000-2*a w/5 ∧ 1/6-(18/25)*a w<b w

def Q7 (w : Pt) (i j : ℤ) : Prop :=
  unitOpen w ∧ 1/60000<n w ∧ n w<1/3 ∧
    ((i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=0 ∧
      ((1/100<a w ∧ 1/3-(7/25)*a w<n w) ∨ patch w)))

theorem proxy {w : Pt} {i j : ℤ} (h : Q7 w i j) : Q w 1 0 :=
  ⟨h.1,h.2.1,h.2.2.1,Or.inl ⟨rfl,rfl⟩⟩

theorem box {w : Pt} {i j : ℤ} (h : Q7 w i j) :
    1/2+1/60000<w.1 ∧ w.1<1 ∧ 1/2+1/60000<w.2 ∧ w.2<1 := Q_box (proxy h)

theorem tags {w : Pt} {i j : ℤ} (h : Q7 w i j) :
    (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) := by
  rcases h.2.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> norm_num

theorem physical_unit {w : Pt} {i j : ℤ} (h : Q7 w i j) : unitOpen (lift w i j) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.1
  rcases h.2.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;>
    simp only [unitOpen,lift,Int.cast_one,Int.cast_zero] <;> constructor <;>
    repeat' first | constructor | linarith

theorem parameters {w : Pt} {i j : ℤ} (h : Q7 w i j) :
    1/60000≤n w ∧ n w≤1/3 ∧ 0≤a w ∧ a w+n w≤1/2 := by
  have bb := box h
  exact ⟨h.2.1.le,h.2.2.1.le,by unfold a; linarith [bb.2.1],
    by unfold a n; linarith [bb.2.2.2]⟩

private theorem middle_tag {x w z : Pt} {i j : ℤ}
    (row : ModRow x (lift w i j) z) : ModRow x (lift w 1 0) z := by
  obtain ⟨k,l,hx,hy⟩ := row
  refine ⟨i+k-1,j+l,?_,?_⟩ <;> simp only [lift] at * <;> push_cast <;> linarith

theorem no_old_pair {x z w : Pt} {i j : ℤ} (hx : P x) (hz : P z) (h : Q7 w i j) :
    ¬ModRow x (lift w i j) z := fun row => old_old_no_new hx hz (proxy h) (middle_tag row)

theorem disjoint_old {p w : Pt} {i j : ℤ} (hp : P p) (hq : Q7 w i j) :
    p ≠ lift w i j := by
  rintro rfl
  apply no_old_pair hp hp hq
  exact ⟨0,0,by push_cast; ring,by push_cast; ring⟩

private theorem carry01 {x z w : ℝ} {k : ℤ} (hx : 0<x ∧ x<1) (hz : 0<z ∧ z<1)
    (hw : 0<w ∧ w<1) (h : x+z=w+k) : k=0 ∨ k=1 := by
  have lo : (-1:ℝ)<k := by linarith [hx.1,hz.1,hw.2]
  have hi : (k:ℝ)<2 := by linarith [hx.2,hz.2,hw.1]
  have l : (-1:ℤ)<k := by exact_mod_cast lo
  have u : k<(2:ℤ) := by exact_mod_cast hi
  omega

theorem mixed_cases {p e m : Pt} {i j u v : ℤ} (hp : P p) (he : Q7 e i j)
    (hm : Q7 m u v) (row : ModRow p (lift m u v) (lift e i j)) :
    (2*n m≤n e ∧ 2*a m-a e≤1/2+(n e-2*n m)) ∨ 2*n m+1/6≤n e ∨
    (1/3-(7/25)*a e≤n e ∧ 1/100≤a e ∧ 2*a m≤a e) ∨
    (1/2-a e-n e≤143/2000-a e/5 ∧ 1/2-a e-n e≤121/1000-2*a e/5 ∧
      2*a m≤a e ∧ a e≤121/400) := by
  by_cases old : Q e i j
  · rcases mixed_branches hp old (proxy hm) (middle_tag row) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · have extra : i=0 ∧ j=0 ∧ patch e := by
      rcases he.2.2.2 with h | h | ⟨h₁,h₂,h | h⟩
      · exact False.elim (old ⟨he.1,he.2.1,he.2.2.1,Or.inl h⟩)
      · exact False.elim (old ⟨he.1,he.2.1,he.2.2.1,Or.inr (Or.inl h)⟩)
      · exact False.elim (old ⟨he.1,he.2.1,he.2.2.1,Or.inr (Or.inr ⟨h₁,h₂,h⟩)⟩)
      · exact ⟨h₁,h₂,h⟩
    obtain ⟨rfl,rfl,facets⟩ := extra
    have bounds := physical_unit he
    obtain ⟨k,l,hx,hy⟩ := row
    have eq₁ : p.1+(lift e 0 0).1=m.1+(u+k : ℤ) := by
      simp only [lift] at hx ⊢
      push_cast; linarith
    have eq₂ : p.2+(lift e 0 0).2=m.2+(v+l : ℤ) := by
      simp only [lift] at hy ⊢
      push_cast; linarith
    have k₁ := carry01 ⟨hp.1.1,hp.1.2.1⟩ ⟨bounds.1,bounds.2.1⟩ ⟨hm.1.1,hm.1.2.1⟩ eq₁
    have k₂ := carry01 hp.1.2.2 bounds.2.2 hm.1.2.2 eq₂
    have ebox := box he
    have mbox := box hm
    have zero₁ : u+k=0 := by
      rcases k₁ with h | h
      · exact h
      · rw [h] at eq₁
        simp only [lift,Int.cast_zero,Int.cast_one] at eq₁
        linarith [hp.1.2.1,ebox.2.1,mbox.1]
    have zero₂ : v+l=0 := by
      rcases k₂ with h | h
      · exact h
      · rw [h] at eq₂
        simp only [lift,Int.cast_zero,Int.cast_one] at eq₂
        linarith [hp.1.2.2.2,ebox.2.2.2,mbox.2.2.1]
    rw [zero₁] at eq₁
    rw [zero₂] at eq₂
    simp only [lift,Int.cast_zero,add_zero] at eq₁ eq₂
    have high := hm.2.2.1
    have low := he.2.1
    unfold n at high low
    have ps : p.1+p.2 < 7/6 := by linarith
    have px : 1/2<p.1 := by
      rcases hp.2.2 with h | h | h
      · exact h.1
      · linarith [h.2.2]
      · linarith [h.2.2.1]
    right; right; right
    obtain ⟨_,top,_,h₁,h₂,_⟩ := facets
    simp only [a,b,n] at h₁ h₂ ⊢
    exact ⟨by linarith,by linarith,by linarith,top.le⟩

theorem all_new {x y z : Pt} {i j k l s t : ℤ}
    (hx : Q7 x i j) (hy : Q7 y k l) (hz : Q7 z s t)
    (row : ModRow (lift x i j) (lift y k l) (lift z s t)) :
    x.1+z.1=2*y.1 ∧ x.2+z.2=2*y.2 ∧ i=s ∧ j=t := by
  obtain ⟨o,p,h₁,h₂⟩ := row
  have bx := box hx
  have bys := box hy
  have bz := box hz
  have xx := NarrowLayerGluing.lift_coordinate x.1 y.1 z.1 (1/2+1/60000) 1 i k s o
    (tags hx).1.1 (tags hx).1.2 (tags hz).1.1 (tags hz).1.2 ⟨bx.1.le,bx.2.1.le⟩
    ⟨bys.1.le,bys.2.1.le⟩ ⟨bz.1.le,bz.2.1.le⟩ (by norm_num) (by
      simp only [lift] at h₁; linarith)
  have yy := NarrowLayerGluing.lift_coordinate x.2 y.2 z.2 (1/2+1/60000) 1 j l t p
    (tags hx).2.1 (tags hx).2.2 (tags hz).2.1 (tags hz).2.2 ⟨bx.2.2.1.le,bx.2.2.2.le⟩
    ⟨bys.2.2.1.le,bys.2.2.2.le⟩ ⟨bz.2.2.1.le,bz.2.2.2.le⟩ (by norm_num) (by
      simp only [lift] at h₂; linarith)
  exact ⟨xx.1,yy.1,xx.2.1,yy.2.1⟩

#print axioms mixed_cases
#print axioms all_new
end SevenRowGeometry
