import ThreeSupportOld

/-! Physical row geometry of a strip with a sloping top and a trimmed lower corner. -/
namespace ThreeSupportGeometry

set_option maxHeartbeats 2000000

abbrev Pt := RefinedRowGeometry.Pt
abbrev unitOpen := RefinedRowGeometry.unitOpen
noncomputable abbrev lift := RefinedRowGeometry.lift
abbrev ModRow := RefinedRowGeometry.ModRow
def P (ε : ℝ) (p : Pt) : Prop :=
  unitOpen p ∧ p.1+p.2<31/26 ∧ ThreeSupportOld.oldCases ε p

theorem old_subset {ε : ℝ} {p : Pt} (hp : P ε p) : ThreeSupportOld.P ε p :=
  hp
noncomputable abbrev a := RefinedRowGeometry.a
noncomputable def b (w : Pt) : ℝ := 1-w.2
noncomputable def n (w : Pt) : ℝ := w.1+w.2-18/13

/-- Three affine lower bounds on the first-coordinate entrance to the new shoulder. -/
noncomputable def left (z : ℝ) : ℝ := min
  (1532016631/14691403734+(47963977/49970761)*(z-167/546))
  (min (388181893/3765904898+(37535697/38427601)*(z-167/546))
       (62759695/610485414+(2045125/2076481)*(z-167/546)))

theorem left_mono : Monotone left := by
  intro s t st
  unfold left
  exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))

def lowGuard (w : Pt) : Prop :=
  19/182 < n w ∨ n w*(771/1274) < (771/1274-a w)*(53/273+2*n w) ∨
    (167/546 < 53/273+2*n w ∧
      n w*(771/1274-left (53/273+2*n w)) < (771/1274-a w)*(53/273+2*n w))

def strip (η : ℝ) (w : Pt) : Prop := unitOpen w ∧ η<n w ∧ n w<110/273 ∧ a w<1/2 ∧
    (n w<167/546 ∨ left (n w)<a w) ∧ lowGuard w
def Q (η : ℝ) (patch : Pt → Prop) (w : Pt) (i j : ℤ) : Prop :=
  strip η w ∧ ((i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=0 ∧ patch w))

theorem base_sum (w : Pt) : a w+b w+n w=8/13 := by
  unfold a RefinedRowGeometry.a b n
  ring

theorem strip_box {η : ℝ} {w : Pt} (hη : 0≤η) (h : strip η w) :
    1/2<w.1 ∧ w.1<1 ∧ 5/13<w.2 ∧ w.2<1 := by
  obtain ⟨⟨_,hx,_,hy⟩,hn,_,ha,_⟩ := h
  unfold a RefinedRowGeometry.a at ha
  unfold n at hn
  exact ⟨by linarith,hx,by linarith,hy⟩

theorem Q_tag_bounds {η : ℝ} {patch : Pt → Prop} {w : Pt} {i j : ℤ}
    (hq : Q η patch w i j) : (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) := by
  rcases hq.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> norm_num

theorem Q_lift_unit {η : ℝ} {patch : Pt → Prop} {w : Pt} {i j : ℤ}
    (hq : Q η patch w i j) : unitOpen (lift w i j) := by
  obtain ⟨⟨⟨hx,hX,hy,hY⟩,_,_⟩,tag⟩ := hq
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;>
    simp only [unitOpen,RefinedRowGeometry.unitOpen,lift,RefinedRowGeometry.lift,
      Int.cast_one,Int.cast_zero] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem P_lift_disjoint {ε η : ℝ} {patch : Pt → Prop} {p w : Pt} {i j : ℤ}
    (hη : 0≤η) (hp : P ε p) (hq : Q η patch w i j) : p ≠ lift w i j := by
  rintro rfl
  obtain ⟨_,cap,ps⟩ := hp
  obtain ⟨⟨⟨_,hx,_,hy⟩,hn,_⟩,tag⟩ := hq
  unfold n at hn
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
  · simp [lift,RefinedRowGeometry.lift] at cap; linarith
  · simp [lift,RefinedRowGeometry.lift] at cap; linarith
  · rcases ps with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨_,h,_,_⟩ <;>
      simp [lift,RefinedRowGeometry.lift] at h <;> linarith

open private carry01 from RefinedRowGeometry

private theorem same_half_base {x y z : ℝ} {i k b t : ℤ}
    (hx : 1/2<x ∧ x<1) (hy : 1/2<y ∧ y<1)
    (hz : 1/2<z ∧ z<1) (hi : 0 ≤ i ∧ i ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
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



private theorem toBase {x z w : Pt} {i j : ℤ} (hx : unitOpen x) (hz : unitOpen z)
    (hw : unitOpen w) (r : ModRow x (lift w i j) z) :
    ∃ k l : ℤ, (k=0 ∨ k=1) ∧ (l=0 ∨ l=1) ∧ x.1+z.1=w.1+k ∧ x.2+z.2=w.2+l := by
  obtain ⟨s,t,h,g⟩ := r
  simp only [lift,RefinedRowGeometry.lift] at h g
  have xeq : x.1+z.1=w.1+(i+s:ℤ) := by push_cast; linarith
  have yeq : x.2+z.2=w.2+(j+t:ℤ) := by push_cast; linarith
  exact ⟨i+s,j+t,carry01 ⟨hx.1,hx.2.1⟩ ⟨hz.1,hz.2.1⟩ ⟨hw.1,hw.2.1⟩ xeq,
    carry01 hx.2.2 hz.2.2 hw.2.2 yeq,xeq,yeq⟩

theorem old_old_no_new {ε η : ℝ} {patch : Pt → Prop} {p z w : Pt} {i j : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (hz : P ε z) (hw : Q η patch w i j) :
    ¬ModRow p (lift w i j) z := by
  intro row
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 hz.1 hw.1.1 row
  obtain ⟨_,pc,ps⟩ := hp
  obtain ⟨_,zc,zs⟩ := hz
  obtain ⟨⟨⟨_,wx,_,wy⟩,wn,wN,_,roof,_⟩,_⟩ := hw
  unfold n at wn wN
  rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | linarith | skip
  all_goals have preP := ThreeSupportOld.tau₁ (p.1+p.2)
  all_goals have preZ := ThreeSupportOld.tau₁ (z.1+z.2)
  all_goals have preP₂ := ThreeSupportOld.tau₂ (p.1+p.2)
  all_goals have preZ₂ := ThreeSupportOld.tau₂ (z.1+z.2)
  all_goals have preP₃ := ThreeSupportOld.tau₃ (p.1+p.2)
  all_goals have preZ₃ := ThreeSupportOld.tau₃ (z.1+z.2)
  all_goals rcases roof with roof|roof <;> simp only [n,a,RefinedRowGeometry.a] at roof <;>
    rcases ps with ⟨p1,p2,p3⟩ | ⟨p1,p2,p3⟩ | ⟨p1,p2,p3,p4⟩ <;>
    rcases zs with ⟨z1,z2,z3⟩ | ⟨z1,z2,z3⟩ | ⟨z1,z2,z3,z4⟩ <;>
      first | linarith | (simp only [left,min_lt_iff] at roof; rcases roof with hr | hr | hr <;> linarith)

theorem all_new_midpoint {η : ℝ} {patch : Pt → Prop} {x y z : Pt} {i j k l t u : ℤ}
    (hη : 0≤η) (hx : Q η patch x i j) (hy : Q η patch y k l) (hz : Q η patch z t u)
    (row : ModRow (lift x i j) (lift y k l) (lift z t u)) :
    x.1+z.1=2*y.1 ∧ x.2+z.2=2*y.2 ∧ i=t ∧ j=u := by
  obtain ⟨s,v,fx,fy⟩ := row
  obtain ⟨x1,x2,x3,x4⟩ := strip_box hη hx.1
  obtain ⟨y1,y2,y3,y4⟩ := strip_box hη hy.1
  obtain ⟨z1,z2,z3,z4⟩ := strip_box hη hz.1
  obtain ⟨hi,hj⟩ := Q_tag_bounds hx
  obtain ⟨ht,hu⟩ := Q_tag_bounds hz
  obtain ⟨xx,ii⟩ := same_half_base ⟨by linarith,x2⟩ ⟨by linarith,y2⟩ ⟨by linarith,z2⟩ hi ht fx
  let sh : ℤ := 2*l+2*v-j-u
  have eq : x.2+z.2-2*y.2=(sh:ℝ) := by
    simp only [lift,RefinedRowGeometry.lift] at fy
    dsimp [sh]; push_cast; linarith
  have level : n x+n z-2*n y=(sh:ℝ) := by unfold n; linarith only [xx,eq]
  have low : (-1:ℝ)<sh := by linarith only [level,hx.1.2.1,hz.1.2.1,hy.1.2.2.1,hη]
  have high : (sh:ℝ)<1 := by linarith only [level,hx.1.2.2.1,hz.1.2.2.1,hy.1.2.1,hη]
  have lo : (-1:ℤ)<sh := by exact_mod_cast low
  have hi' : sh<(1:ℤ) := by exact_mod_cast high
  have zero : sh=0 := by omega
  have jj : j=u := by dsimp [sh] at zero; omega
  rw [zero] at eq
  norm_num at eq
  exact ⟨xx,by linarith,ii,jj⟩

theorem mixed_odd {ε η : ℝ} {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (he : Q η patch e i j)
    (hm : Q η patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) :
    2*n m<n e ∧ (23/21<p.1+p.2 ∨ (53/273+2*n m<n e ∧ n m<19/182)) := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (Q_lift_unit he) hm.1.1 row
  obtain ⟨eX,ex,eY,ey⟩ := strip_box hη he.1
  obtain ⟨mX,mx,mY,my⟩ := strip_box hη hm.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨⟨_,en,eN,_⟩,_⟩ := he
  obtain ⟨⟨_,mn,mN,_⟩,_⟩ := hm
  unfold n at en eN mn mN ⊢
  rcases odd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [lift,RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | exfalso; linarith | skip
  all_goals rcases ps with ⟨p1,p2,p3⟩ | ⟨p1,p2,p3⟩ | ⟨p1,p2,p3,p4⟩
  all_goals have wall := ThreeSupportOld.tau₁ (p.1+p.2)
  all_goals try have wallPos := ThreeSupportOld.tau_nonneg (p.1+p.2) (by linarith) cap
  all_goals first | (exfalso; linarith) | exact ⟨by linarith, Or.inl (by linarith)⟩ | exact ⟨by linarith, Or.inr ⟨by linarith,by linarith⟩⟩

theorem mixed_upper {ε η : ℝ} {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (he : Q η patch e i j)
    (hm : Q η patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) (upper : 23/21 < p.1+p.2) :
    n e-2*n m=2*(31/26-(p.1+p.2)) ∧ 2*ThreeSupportOld.tau (p.1+p.2) ≤ 2*b m-b e := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (Q_lift_unit he) hm.1.1 row
  obtain ⟨eX,ex,eY,ey⟩ := strip_box hη he.1
  obtain ⟨mX,mx,mY,my⟩ := strip_box hη hm.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨⟨_,en,eN,_⟩,_⟩ := he
  obtain ⟨⟨_,mn,mN,_⟩,_⟩ := hm
  unfold n at en eN mn mN ⊢
  unfold b
  rcases odd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [lift,RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | exfalso; linarith | skip
  all_goals rcases ps with ⟨p1,p2,p3⟩ | ⟨p1,p2,p3⟩ | ⟨p1,p2,p3,p4⟩
  all_goals have wall := ThreeSupportOld.tau₁ (p.1+p.2)
  all_goals try have wallPos := ThreeSupportOld.tau_nonneg (p.1+p.2) (by linarith) cap
  all_goals first | (exfalso; linarith) | exact ⟨by linarith,by linarith⟩

theorem mixed_zero {ε η : ℝ} {patch : Pt → Prop} {p e m : Pt} {u v : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (he : Q η patch e 0 0)
    (hm : Q η patch m u v) (row : ModRow p (lift m u v) (lift e 0 0)) :
    2*a m<a e := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (Q_lift_unit he) hm.1.1 row
  obtain ⟨eX,ex,eY,ey⟩ := strip_box hη he.1
  obtain ⟨mX,mx,mY,my⟩ := strip_box hη hm.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨⟨_,en,eN,_⟩,_⟩ := he
  obtain ⟨⟨_,mn,mN,_⟩,_⟩ := hm
  unfold n at en eN mn mN
  unfold a RefinedRowGeometry.a
  rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [lift,RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | exfalso; linarith | skip
  all_goals rcases ps with ⟨p1,p2,p3⟩ | ⟨p1,p2,p3⟩ | ⟨p1,p2,p3,p4⟩
  all_goals have wall := ThreeSupportOld.tau₁ (p.1+p.2)
  all_goals try have wallPos := ThreeSupportOld.tau_nonneg (p.1+p.2) (by linarith) cap
  all_goals linarith

#print axioms old_subset
#print axioms old_old_no_new
#print axioms mixed_odd
#print axioms mixed_upper
#print axioms mixed_zero
#print axioms all_new_midpoint
end ThreeSupportGeometry
