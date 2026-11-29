import Mathlib.Tactic

/-! Exact modular-row geometry for the six open polygons of the refined tile. -/
namespace RefinedRowGeometry

abbrev Pt := ℝ × ℝ

def unitOpen (p : Pt) : Prop := 0<p.1 ∧ p.1<1 ∧ 0<p.2 ∧ p.2<1
def oldCases (p : Pt) : Prop :=
  (1/2<p.1 ∧ 2/3<p.1+p.2 ∧ p.1+p.2<7/6) ∨
  (1/2<p.1 ∧ p.2<1/2 ∧ 7/6+1/1000000<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ 7/6+1/1000000<p.1+p.2 ∧ 3/2+1/1000000<2*p.1+p.2)
def P (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<5/4 ∧ oldCases p
noncomputable def a (w : Pt) : ℝ := 1-w.1
noncomputable def n (w : Pt) : ℝ := w.1+w.2-3/2
def Q (w : Pt) (i j : ℤ) : Prop :=
  unitOpen w ∧ 1/60000<n w ∧ n w<1/3 ∧
  ((i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=0 ∧ 1/100<a w ∧ 1/3-(7/25)*a w<n w))
noncomputable def lift (w : Pt) (i j : ℤ) : Pt := ((w.1+i)/2,(w.2+j)/2)
def ModRow (x y z : Pt) : Prop :=
  ∃ k l : ℤ, x.1+z.1=2*y.1+k ∧ x.2+z.2=2*y.2+l

theorem P_unit {p : Pt} (h : P p) : unitOpen p := h.1
theorem Q_box {w : Pt} {i j : ℤ} (h : Q w i j) :
    1/2+1/60000<w.1 ∧ w.1<1 ∧ 1/2+1/60000<w.2 ∧ w.2<1 := by
  obtain ⟨⟨_,hu,_,hv⟩,hl,_,_⟩ := h
  unfold n at hl
  exact ⟨by linarith,hu,by linarith,hv⟩
theorem Q_tag_bounds {w : Pt} {i j : ℤ} (h : Q w i j) :
    (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) := by
  rcases h.2.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> norm_num

theorem Q_lift_unit {w : Pt} {i j : ℤ} (h : Q w i j) : unitOpen (lift w i j) := by
  obtain ⟨hx,hX,hy,hY⟩ := h.1
  rcases h.2.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;>
    simp only [unitOpen,lift,Int.cast_one,Int.cast_zero] <;> constructor <;>
    repeat' first | constructor | linarith

theorem P_lift_disjoint {p w : Pt} {i j : ℤ} (hp : P p) (hq : Q w i j) :
    p ≠ lift w i j := by
  rintro rfl
  obtain ⟨_,cap,hcases⟩ := hp
  obtain ⟨⟨_,hx,_,hy⟩,hn,_,tag⟩ := hq
  unfold n at hn
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
  · simp only [lift,Int.cast_one,Int.cast_zero] at cap; linarith
  · simp only [lift,Int.cast_one,Int.cast_zero] at cap; linarith
  · rcases hcases with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨_,h,_,_⟩ <;>
      simp only [lift,Int.cast_zero] at h <;> linarith

private theorem carry01 {x z w : ℝ} {k : ℤ} (hx : 0<x ∧ x<1) (hz : 0<z ∧ z<1)
    (hw : 0<w ∧ w<1) (h : x+z=w+k) : k=0 ∨ k=1 := by
  have lo : (-1:ℝ)<k := by linarith [hx.1,hz.1,hw.2]
  have hi : (k:ℝ)<2 := by linarith [hx.2,hz.2,hw.1]
  have l : (-1:ℤ)<k := by exact_mod_cast lo
  have u : k<(2:ℤ) := by exact_mod_cast hi
  omega

private theorem toBase {x z w : Pt} {i j : ℤ} (hx : unitOpen x) (hz : unitOpen z)
    (hw : Q w i j) (r : ModRow x (lift w i j) z) :
    ∃ k l : ℤ, (k=0 ∨ k=1) ∧ (l=0 ∨ l=1) ∧ x.1+z.1=w.1+k ∧ x.2+z.2=w.2+l := by
  obtain ⟨s,t,h,g⟩ := r
  simp only [lift] at h g
  have first : x.1+z.1=w.1+(i+s:ℤ) := by push_cast; linarith
  have second : x.2+z.2=w.2+(j+t:ℤ) := by push_cast; linarith
  exact ⟨i+s,j+t,carry01 ⟨hx.1,hx.2.1⟩ ⟨hz.1,hz.2.1⟩ ⟨hw.1.1,hw.1.2.1⟩ first,
    carry01 hx.2.2 hz.2.2 hw.1.2.2 second,first,second⟩

theorem old_old_no_new {p z w : Pt} {i j : ℤ} (hp : P p) (hz : P z) (hq : Q w i j) :
    ¬ ModRow p (lift w i j) z := by
  intro hr
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 hz.1 hq hr
  obtain ⟨_,pc,ps⟩ := hp
  obtain ⟨_,zc,zs⟩ := hz
  obtain ⟨⟨_,wx,_,wy⟩,wn,wN,_⟩ := hq
  unfold n at wn wN
  rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | linarith | skip
  rcases ps with ⟨p1,p2,p3⟩ | ⟨p1,p2,p3⟩ | ⟨p1,p2,p3,p4⟩ <;>
    rcases zs with ⟨z1,z2,z3⟩ | ⟨z1,z2,z3⟩ | ⟨z1,z2,z3,z4⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem mixed_branches {p e m : Pt} {i j u v : ℤ} (hp : P p) (hq : Q e i j)
    (hm : Q m u v) (row : ModRow p (lift m u v) (lift e i j)) :
    (2*n m ≤ n e ∧ 2*a m-a e ≤ 1/2+(n e-2*n m)) ∨ 2*n m+1/6 ≤ n e ∨
    (1/3-(7/25)*a e ≤ n e ∧ 1/100 ≤ a e ∧ 2*a m ≤ a e) := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (Q_lift_unit hq) hm row
  obtain ⟨eX,ex,eY,ey⟩ := Q_box hq
  obtain ⟨mX,mx,mY,my⟩ := Q_box hm
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨_,en,eN,tag⟩ := hq
  obtain ⟨_,mn,mN,_⟩ := hm
  unfold n at en eN mn mN ⊢
  unfold a
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,am,patch⟩ <;>
    rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [lift,Int.cast_zero,Int.cast_one] at fx fy
  all_goals try (unfold n a at patch; unfold a at am)
  all_goals first | exfalso; linarith | skip
  all_goals rcases ps with ⟨p1,p2,p3⟩ | ⟨p1,p2,p3⟩ | ⟨p1,p2,p3,p4⟩
  all_goals first | exfalso; linarith | left; constructor <;> linarith |
    right; left; linarith | right; right; refine ⟨?_,?_,?_⟩ <;> linarith

private theorem same_base {x y z : ℝ} {i k b t : ℤ}
    (hx : 1/2+1/60000<x ∧ x<1) (hy : 1/2+1/60000<y ∧ y<1)
    (hz : 1/2+1/60000<z ∧ z<1) (hi : 0 ≤ i ∧ i ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (row : (x+i)/2+(z+b)/2=2*((y+k)/2)+t) : x+z=2*y ∧ i=b := by
  let d : ℤ := 2*k+2*t-i-b
  have eq : x+z-2*y=(d:ℝ) := by dsimp [d]; push_cast; linarith
  have low : (-1:ℝ)<d := by linarith [hx.1,hz.1,hy.2]
  have high : (d:ℝ)<1 := by linarith [hx.2,hz.2,hy.1]
  have l : (-1:ℤ)<d := by exact_mod_cast low
  have h : d<(1:ℤ) := by exact_mod_cast high
  have zero : d=0 := by omega
  have tag : i=b := by dsimp [d] at zero; omega
  rw [zero] at eq
  norm_num at eq
  exact ⟨by linarith,tag⟩

theorem all_new_midpoint {x y z : Pt} {i j k l b c : ℤ}
    (hx : Q x i j) (hy : Q y k l) (hz : Q z b c)
    (row : ModRow (lift x i j) (lift y k l) (lift z b c)) :
    x.1+z.1=2*y.1 ∧ x.2+z.2=2*y.2 ∧ i=b ∧ j=c := by
  obtain ⟨s,t,fx,fy⟩ := row
  obtain ⟨x1,x2,x3,x4⟩ := Q_box hx
  obtain ⟨y1,y2,y3,y4⟩ := Q_box hy
  obtain ⟨z1,z2,z3,z4⟩ := Q_box hz
  obtain ⟨hi,hj⟩ := Q_tag_bounds hx
  obtain ⟨hb,hc⟩ := Q_tag_bounds hz
  obtain ⟨xx,ii⟩ := same_base ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨z1,z2⟩ hi hb fx
  obtain ⟨yy,jj⟩ := same_base ⟨x3,x4⟩ ⟨y3,y4⟩ ⟨z3,z4⟩ hj hc fy
  exact ⟨xx,yy,ii,jj⟩

#print axioms old_old_no_new
#print axioms mixed_branches
#print axioms all_new_midpoint
#print axioms P_lift_disjoint
end RefinedRowGeometry
