import HorizonRidgeParameters
import ThreeSupportGeometry
import ParametricSlantUpper

/-! Row geometry is shared throughout the nearby flat-wall parameter box. -/
namespace HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt unitOpen ModRow lift)
noncomputable section
variable {f : Data}
set_option maxHeartbeats 3000000

theorem base_sum (f : Data) (w : Pt) : a w+b w+f.n w=f.L := by
  unfold a RefinedRowGeometry.a b n
  ring

theorem strip_box {w : Pt} (g : f.strip w) : 1/2<w.1 ∧ w.1<1 ∧ 5/12<w.2 ∧ w.2<1 := by
  obtain ⟨⟨_,hx,_,hy⟩,hn,_,ha,_⟩ := g
  unfold a RefinedRowGeometry.a at ha
  unfold n at hn
  exact ⟨by linarith,hx,by linarith only [hn,hx,f.Lhi,f.epos],hy⟩

theorem Q_tag_bounds {patch : Pt → Prop} {w : Pt} {i j : ℤ}
    (hq : f.Q patch w i j) : (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) := by
  rcases hq.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> norm_num

theorem Q_lift_unit {patch : Pt → Prop} {w : Pt} {i j : ℤ} (hq : f.Q patch w i j) :
    unitOpen (lift w i j) := by
  obtain ⟨⟨⟨hx,hX,hy,hY⟩,_,_⟩,tag⟩ := hq
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;>
    simp only [RefinedRowGeometry.unitOpen,RefinedRowGeometry.lift,
      Int.cast_one,Int.cast_zero] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem P_lift_disjoint {patch : Pt → Prop} {p w : Pt} {i j : ℤ}
    (hp : f.P p) (hq : f.Q patch w i j) : p ≠ lift w i j := by
  rintro rfl
  obtain ⟨_,cap,ps⟩ := hp
  obtain ⟨⟨⟨_,hx,_,hy⟩,hn,_⟩,tag⟩ := hq
  unfold n at hn
  have ep := f.epos
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
  · simp [RefinedRowGeometry.lift] at cap; linarith
  · simp [RefinedRowGeometry.lift] at cap; linarith
  · rcases ps with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨_,h,_,_⟩ <;>
      simp [RefinedRowGeometry.lift] at h <;> linarith

open private same_half_base toBase from ThreeSupportGeometry

theorem old_old_no_new {patch : Pt → Prop} {p z w : Pt} {i j : ℤ}
    (hp : f.P p) (hz : f.P z) (hw : f.Q patch w i j) : ¬ModRow p (lift w i j) z := by
  intro row
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 hz.1 hw.1.1 row
  obtain ⟨_,pc,ps⟩ := hp
  obtain ⟨_,zc,zs⟩ := hz
  obtain ⟨⟨⟨_,wx,_,wy⟩,wn,_,_,roof⟩,_⟩ := hw
  unfold n at wn
  have ep := f.epos
  have ll := f.Llo
  have lh := f.Lhi
  rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | linarith | skip
  all_goals rcases roof with roof|roof <;> simp only [n,a,RefinedRowGeometry.a] at roof <;>
    rcases ps with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;>
    rcases zs with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;>
    simp only [start,T,h] at * <;> linarith

theorem all_new_midpoint {patch : Pt → Prop} {x y z : Pt} {i j k l t u : ℤ}
    (hx : f.Q patch x i j) (hy : f.Q patch y k l) (hz : f.Q patch z t u)
    (row : ModRow (lift x i j) (lift y k l) (lift z t u)) :
    x.1+z.1=2*y.1 ∧ x.2+z.2=2*y.2 ∧ i=t ∧ j=u := by
  have hη := f.epos.le
  have Hhi : f.H≤3/8 := by dsimp [H,h,V]; linarith only [f.Lhi]
  obtain ⟨s,v,fx,fy⟩ := row
  obtain ⟨x1,x2,x3,x4⟩ := strip_box hx.1
  obtain ⟨y1,y2,y3,y4⟩ := strip_box hy.1
  obtain ⟨z1,z2,z3,z4⟩ := strip_box hz.1
  obtain ⟨hi,hj⟩ := Q_tag_bounds hx
  obtain ⟨ht,hu⟩ := Q_tag_bounds hz
  obtain ⟨xx,ii⟩ := same_half_base ⟨by linarith,x2⟩ ⟨by linarith,y2⟩ ⟨by linarith,z2⟩ hi ht fx
  let sh : ℤ := 2*l+2*v-j-u
  have eq : x.2+z.2-2*y.2=(sh:ℝ) := by
    simp only [RefinedRowGeometry.lift] at fy
    dsimp [sh]; push_cast; linarith
  have level : f.n x+f.n z-2*f.n y=(sh:ℝ) := by unfold n; linarith only [xx,eq]
  have low : (-1:ℝ)<sh := by linarith only [level,hx.1.2.1,hz.1.2.1,hy.1.2.2.1,hη,Hhi]
  have high : (sh:ℝ)<1 := by linarith only [level,hx.1.2.2.1,hz.1.2.2.1,hy.1.2.1,hη,Hhi]
  have lo : (-1:ℤ)<sh := by exact_mod_cast low
  have hi' : sh<(1:ℤ) := by exact_mod_cast high
  have zero : sh=0 := by omega
  have jj : j=u := by dsimp [sh] at zero; omega
  rw [zero] at eq
  norm_num at eq
  exact ⟨xx,by linarith,ii,jj⟩

/-- Classification of both positive-advancement cases on a mixed odd row. -/
theorem mixed_odd {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ} (hp : f.P p)
    (he : f.Q patch e i j) (hm : f.Q patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) :
    2*f.n m<f.n e ∧ ((f.L+1/2<p.1+p.2 ∧ 4*f.e≤2*b m-b e) ∨
      (f.D+2*f.n m<f.n e ∧ f.n m<f.K)) := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (Q_lift_unit he) hm.1.1 row
  obtain ⟨eX,ex,eY,ey⟩ := strip_box he.1
  obtain ⟨mX,mx,mY,my⟩ := strip_box hm.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨⟨_,en,eN,_⟩,_⟩ := he
  obtain ⟨⟨_,mn,mN,_⟩,_⟩ := hm
  have ll := f.Llo
  have lh := f.Lhi
  have ep := f.epos
  have eh := f.ehi
  simp only [n,b,D,K,H,h,V] at en eN mn mN ps ⊢
  rcases odd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | exfalso; linarith | skip
  all_goals rcases ps with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩
  all_goals first | (exfalso; linarith) |
    exact ⟨by linarith,Or.inl ⟨by linarith,by linarith⟩⟩ |
    exact ⟨by linarith,Or.inr ⟨by linarith,by linarith⟩⟩

theorem mixed_zero {patch : Pt → Prop} {p e m : Pt} {u v : ℤ} (hp : f.P p)
    (he : f.Q patch e 0 0) (hm : f.Q patch m u v)
    (row : ModRow p (lift m u v) (lift e 0 0)) : 2*a m<a e := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (Q_lift_unit he) hm.1.1 row
  obtain ⟨eX,ex,eY,ey⟩ := strip_box he.1
  obtain ⟨mX,mx,mY,my⟩ := strip_box hm.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨⟨_,en,eN,_⟩,_⟩ := he
  obtain ⟨⟨_,mn,mN,_⟩,_⟩ := hm
  have ll := f.Llo
  have lh := f.Lhi
  have ep := f.epos
  have eh := f.ehi
  simp only [n,H,h,V] at en eN mn mN
  unfold a RefinedRowGeometry.a
  rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | exfalso; linarith | skip
  all_goals rcases ps with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;> linarith

theorem mixed_odd_ratio {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ} (hp : f.P p)
    (he : f.Q patch e i j) (hm : f.Q patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) :
    (1+f.e)*f.n m*(f.C-a e)≤f.n e*(f.C-a m) := by
  have mn := f.epos.le.trans hm.1.2.1.le
  have ma := hm.1.2.2.2.1
  have ea : 0≤a e := by unfold a RefinedRowGeometry.a; linarith only [he.1.1.2.1]
  have eb : 0≤b e := by unfold b; linarith only [he.1.1.2.2.2]
  have Mpos : 0≤f.C0-a m := by dsimp [C0]; linarith only [ma,f.Llo,f.ehi]
  obtain ⟨advance,mode⟩ := mixed_odd hp he hm odd row
  have root : f.n m*(f.C0-a e)≤f.n e*(f.C0-a m) := by
    rcases mode with ⟨_,wall⟩|⟨high,low⟩
    · apply ParametricSlantUpper.upper_root_at (xi:=2*f.e) (M:=f.C0-1/2) (U:=1)
        (by linarith only [f.epos]) (by dsimp [C0]; ring) (f.base_sum m) (f.base_sum e)
        ma.le mn eb advance.le (by norm_num)
      · dsimp [C0]; linarith only [f.Llo,f.ehi]
      · linarith only [wall]
    · have lc : f.start+f.D+2*f.n m-f.h ≤ a e := by
        rcases he.1.2.2.2.2 with lo|up
        · have dh : f.h≤f.D := by dsimp [h,D]; linarith only [f.Lhi]
          linarith only [lo,high,mn,dh]
        · linarith only [up,high]
      have g := f.lower_guard mn low.le ma.le
      have l := mul_le_mul_of_nonneg_left lc mn
      have r := mul_le_mul_of_nonneg_right high.le Mpos
      nlinarith only [g,l,r]
  have ec : f.C=f.C0+f.e := by dsimp [C,C0]; ring
  have cle : f.C-a e≤1 := by dsimp [C]; linarith only [f.Lhi,f.epos,ea]
  have sym := mul_le_mul_of_nonneg_left cle f.epos.le
  have enlarge : (1+f.e)*(f.C-a e)≤(f.C0-a e)+2*f.e := by linarith [ec,sym]
  have first := mul_le_mul_of_nonneg_left enlarge mn
  have second := mul_le_mul_of_nonneg_right advance.le f.epos.le
  calc
    _ ≤ f.n e*(f.C0-a m)+f.n e*f.e := by nlinarith only [root,first,second]
    _ = f.n e*(f.C-a m) := by rw [ec]; ring

#print axioms old_old_no_new
#print axioms all_new_midpoint
#print axioms mixed_zero
#print axioms mixed_odd_ratio
end
end HorizonRidgeParameters.Data
