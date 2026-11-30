import ThreeSupportGeometry
import ParametricSlantUpper
import FlatCornerData

/-! The physical strips at d=1/3, L=7/12, with a constant old wall, a
diagonal corner cut and no lower guard. All coordinates use ordinary
representatives in the open unit square and the exact modular row predicate. -/
namespace FlatCornerGeometry
set_option maxHeartbeats 3000000

theorem P_unit {p : Pt} (hp : P p) : unitOpen p := hp.1
theorem measurable_P : MeasurableSet {p : Pt | P p} := by
  simp only [P,RefinedRowGeometry.unitOpen,Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals apply measurableSet_lt <;> fun_prop

theorem measurable_strip : MeasurableSet {w : Pt | strip w} := by
  simp only [strip,unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals apply measurableSet_lt <;> fun_prop

theorem base_sum (w : Pt) : a w+b w+n w=7/12 := by
  unfold a RefinedRowGeometry.a b n
  ring

theorem strip_box {w : Pt} (h : strip w) : 1/2<w.1 ∧ w.1<1 ∧ 5/12<w.2 ∧ w.2<1 := by
  obtain ⟨⟨_,hx,_,hy⟩,hn,_,ha,_⟩ := h
  unfold a RefinedRowGeometry.a at ha
  unfold n ε at hn
  exact ⟨by linarith,hx,by linarith,hy⟩

theorem Q_tag_bounds {patch : Pt → Prop} {w : Pt} {i j : ℤ}
    (hq : Q patch w i j) : (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) := by
  rcases hq.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> norm_num

theorem Q_lift_unit {patch : Pt → Prop} {w : Pt} {i j : ℤ} (hq : Q patch w i j) :
    unitOpen (lift w i j) := by
  obtain ⟨⟨⟨hx,hX,hy,hY⟩,_,_⟩,tag⟩ := hq
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;>
    simp only [unitOpen,RefinedRowGeometry.unitOpen,lift,RefinedRowGeometry.lift,
      Int.cast_one,Int.cast_zero] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem P_lift_disjoint {patch : Pt → Prop} {p w : Pt} {i j : ℤ}
    (hp : P p) (hq : Q patch w i j) : p ≠ lift w i j := by
  rintro rfl
  obtain ⟨_,cap,ps⟩ := hp
  obtain ⟨⟨⟨_,hx,_,hy⟩,hn,_⟩,tag⟩ := hq
  unfold n ε at hn
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
  · simp [lift,RefinedRowGeometry.lift] at cap; linarith
  · simp [lift,RefinedRowGeometry.lift] at cap; linarith
  · rcases ps with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨_,h,_,_⟩ <;>
      simp [lift,RefinedRowGeometry.lift] at h <;> linarith

open private same_half_base toBase from ThreeSupportGeometry

theorem old_old_no_new {patch : Pt → Prop} {p z w : Pt} {i j : ℤ}
    (hp : P p) (hz : P z) (hw : Q patch w i j) : ¬ModRow p (lift w i j) z := by
  intro row
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 hz.1 hw.1.1 row
  obtain ⟨_,pc,ps⟩ := hp
  obtain ⟨_,zc,zs⟩ := hz
  obtain ⟨⟨⟨_,wx,_,wy⟩,wn,_,_,roof⟩,_⟩ := hw
  unfold n ε at wn
  rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | linarith | skip
  all_goals rcases roof with roof|roof <;> simp only [n,a,RefinedRowGeometry.a] at roof <;>
    rcases ps with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;>
    rcases zs with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;>
    simp only [ξ,ε,δ] at * <;> linarith

theorem all_new_midpoint {patch : Pt → Prop} {x y z : Pt} {i j k l t u : ℤ}
    (hx : Q patch x i j) (hy : Q patch y k l) (hz : Q patch z t u)
    (row : ModRow (lift x i j) (lift y k l) (lift z t u)) :
    x.1+z.1=2*y.1 ∧ x.2+z.2=2*y.2 ∧ i=t ∧ j=u := by
  have hη : (0:ℝ)≤ε := by norm_num [ε]
  obtain ⟨s,v,fx,fy⟩ := row
  obtain ⟨x1,x2,x3,x4⟩ := strip_box hx.1
  obtain ⟨y1,y2,y3,y4⟩ := strip_box hy.1
  obtain ⟨z1,z2,z3,z4⟩ := strip_box hz.1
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

/-- The upper branch pays horizontal wall clearance, while the lower branch
advances by 1/4 and has middle level below 1/16. -/
theorem mixed_odd {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ} (hp : P p)
    (he : Q patch e i j) (hm : Q patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) :
    2*n m<n e ∧ ((13/12<p.1+p.2 ∧ 2*ξ≤2*b m-b e) ∨
      (1/4+2*n m<n e ∧ n m<1/16)) := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (Q_lift_unit he) hm.1.1 row
  obtain ⟨eX,ex,eY,ey⟩ := strip_box he.1
  obtain ⟨mX,mx,mY,my⟩ := strip_box hm.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨⟨_,en,eN,_⟩,_⟩ := he
  obtain ⟨⟨_,mn,mN,_⟩,_⟩ := hm
  simp only [n,b,ξ,ε,δ] at en eN mn mN ps ⊢
  rcases odd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [lift,RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | exfalso; linarith | skip
  all_goals rcases ps with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩
  all_goals first | (exfalso; linarith) |
    exact ⟨by linarith,Or.inl ⟨by linarith,by linarith⟩⟩ |
    exact ⟨by linarith,Or.inr ⟨by linarith,by linarith⟩⟩

theorem mixed_zero {patch : Pt → Prop} {p e m : Pt} {u v : ℤ} (hp : P p)
    (he : Q patch e 0 0) (hm : Q patch m u v)
    (row : ModRow p (lift m u v) (lift e 0 0)) : 2*a m<a e := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (Q_lift_unit he) hm.1.1 row
  obtain ⟨eX,ex,eY,ey⟩ := strip_box he.1
  obtain ⟨mX,mx,mY,my⟩ := strip_box hm.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨⟨_,en,eN,_⟩,_⟩ := he
  obtain ⟨⟨_,mn,mN,_⟩,_⟩ := hm
  simp only [n,ξ,ε,δ] at en eN mn mN ps
  unfold a RefinedRowGeometry.a
  rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [lift,RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one] at fx fy
  all_goals first | exfalso; linarith | skip
  all_goals rcases ps with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;> linarith

theorem no_lower_guard {t x : ℝ} (tp : 0≤t) (tm : t≤1/16) (xm : x≤1/2) :
    t*(C0-(1/12+ξ-δ+2*t)) ≤ (1/4+2*t)*(C0-x) := by
  have p := mul_nonneg (show 0≤1/16-t by linarith)
    (show 0≤1/3+δ-2*t-2/16 by unfold δ; linarith)
  have s := mul_nonneg (show 0≤1/4+2*t by linarith) (show 0≤1/2-x by linarith)
  unfold C0 ξ ε δ at *
  nlinarith only [p,s]

theorem mixed_odd_ratio {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ} (hp : P p)
    (he : Q patch e i j) (hm : Q patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) :
    (1+ε)*n m*(C-a e)≤n e*(C-a m) := by
  have ep : 0≤ε := by norm_num [ε]
  have xp : 0≤ξ := by norm_num [ε,ξ]
  have mn : 0≤n m := ep.trans hm.1.2.1.le
  have ma := hm.1.2.2.2.1
  have ea : 0≤a e := by unfold a RefinedRowGeometry.a; linarith only [he.1.1.2.1]
  have eb : 0≤b e := by unfold b; linarith only [he.1.1.2.2.2]
  have Mpos : 0≤C0-a m := by unfold C0 ξ ε; linarith only [ma]
  obtain ⟨advance,mode⟩ := mixed_odd hp he hm odd row
  have root : n m*(C0-a e)≤n e*(C0-a m) := by
    rcases mode with ⟨_,wall⟩|⟨high,low⟩
    · apply ParametricSlantUpper.upper_root_at (M:=C0-1/2) (U:=1) xp (by unfold C0; ring)
        (base_sum m) (base_sum e) ma.le mn eb advance.le (by norm_num)
      · unfold C0 ξ ε
        linarith
      · simpa using wall
    · have lc : 1/12+ξ-δ+2*n m ≤ a e := by
        rcases he.1.2.2.2.2 with lo|up
        · linarith only [lo,high,mn]
        · linarith only [up,high]
      have g := no_lower_guard mn low.le ma.le
      have l := mul_le_mul_of_nonneg_left lc mn
      have r := mul_le_mul_of_nonneg_right high.le Mpos
      nlinarith only [g,l,r]
  have enlarge : (1+ε)*(C-a e)≤(C0-a e)+2*ε := by
    unfold C C0 ξ ε
    linarith only [ea]
  have first := mul_le_mul_of_nonneg_left enlarge mn
  have second := mul_le_mul_of_nonneg_right advance.le ep
  have ec : C=C0+ε := by norm_num [C,C0,ξ,ε]
  calc
    _ ≤ n e*(C0-a m)+n e*ε := by nlinarith only [root,first,second]
    _ = n e*(C-a m) := by rw [ec]; ring

#print axioms old_old_no_new
#print axioms all_new_midpoint
#print axioms mixed_zero
#print axioms no_lower_guard
#print axioms mixed_odd_ratio
end FlatCornerGeometry
