import CornerTradeGeometry

/-! Retain the portion of the lower old rectangle lying above its diagonal
and keep exactly the shifted new sheets of CornerTradeGeometry. -/
namespace CornerTriangleGeometry
open CornerTradeGeometry (Pt unitOpen lift ModRow a b n left lowGuard strip Q u)
open private toBase from ThreeSupportGeometry

set_option maxHeartbeats 5000000

noncomputable def g : ℝ := 47963977/49970761

def P (ε : ℝ) (p : Pt) : Prop :=
  ThreeSupportOld.P ε p ∧
  (23/21<p.1+p.2 ∨ u<p.1-1/2+g*(p.1+p.2-25/42))

theorem old_subset {ε : ℝ} {p : Pt} (hp : P ε p) : ThreeSupportOld.P ε p := hp.1
theorem P_unit {ε : ℝ} {p : Pt} (hp : P ε p) : unitOpen p := hp.1.1

theorem measurable_P (ε : ℝ) : MeasurableSet {p : Pt | P ε p} := by
  simp only [P,ThreeSupportOld.P,ThreeSupportOld.oldCases,ThreeSupportOld.tau,
    RefinedRowGeometry.unitOpen,Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals apply measurableSet_lt <;> fun_prop

theorem rectangle_subset {ε : ℝ} {p : Pt} (he : 0≤ε) (hp : CornerTradeGeometry.P ε p) :
    P ε p := by
  refine ⟨hp.1,?_⟩
  rcases hp.1.2.2 with ⟨px,sa,sb⟩ | ⟨_,_,s⟩ | ⟨_,_,s,_⟩
  · right
    rcases hp.2 with hx | hs <;> unfold u g at * <;> linarith
  · left; linarith
  · left; linarith

theorem P_lift_disjoint {ε η : ℝ} {patch : Pt → Prop} {p w : Pt} {i j : ℤ}
    (hη : 0≤η) (hp : P ε p) (hq : Q η patch w i j) : p ≠ lift w i j := by
  rintro rfl
  obtain ⟨_,cap,ps⟩ := old_subset hp
  obtain ⟨⟨⟨_,hx,_,hy⟩,hn,_⟩,tag⟩ := hq
  unfold n at hn
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
  · simp [lift,RefinedRowGeometry.lift] at cap; linarith
  · simp [lift,RefinedRowGeometry.lift] at cap; linarith
  · rcases ps with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨_,h,_,_⟩ <;>
      simp [lift,RefinedRowGeometry.lift] at h <;> linarith

theorem old_old_no_new {ε η : ℝ} {patch : Pt → Prop} {p z w : Pt} {i j : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (hz : P ε z) (hw : Q η patch w i j) :
    ¬ModRow p (lift w i j) z := by
  intro row
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase (P_unit hp) (P_unit hz) hw.1.1 row
  have pkeep := hp.2
  have zkeep := hz.2
  unfold u g at pkeep zkeep
  obtain ⟨_,pc,ps⟩ := old_subset hp
  obtain ⟨_,zc,zs⟩ := old_subset hz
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
      first | linarith | skip
  all_goals simp only [left,ThreeSupportGeometry.left,u,sub_lt_iff_lt_add,min_lt_iff] at roof
  all_goals rcases roof with hr|hr|hr
  all_goals first | linarith |
    (rcases pkeep with keep|keep <;> rcases zkeep with keep'|keep' <;> linarith)


/-- Every old endpoint of an odd mixed row lies above the top of the cut. -/
private theorem odd_old_remains {ε η : ℝ} {patch : Pt → Prop} {p e m : Pt} {i j v w : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : ThreeSupportOld.P ε p) (he : Q η patch e i j)
    (hm : Q η patch m v w) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m v w) (lift e i j)) : CornerTradeGeometry.P ε p := by
  refine ⟨hp,Or.inr ?_⟩
  have lb : 25/42<p.1+p.2 := by
    rcases hp.2.2 with ⟨_,h,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h,_⟩ <;> linarith
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase hp.1 (CornerTradeGeometry.Q_lift_unit he) hm.1.1 row
  have mn := hm.1.2.1
  have mN := hm.1.2.2.1
  have en := he.1.2.1
  have eN := he.1.2.2.1
  unfold n at mn mN en eN
  rcases odd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases ks with rfl|rfl <;> rcases ls with rfl|rfl <;>
    simp only [lift,RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one] at fx fy <;> linarith

theorem mixed_odd {ε η : ℝ} {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (he : Q η patch e i j)
    (hm : Q η patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) :
    2*n m<n e ∧ (23/21<p.1+p.2 ∨ (53/273+2*n m<n e ∧ n m<19/182)) :=
  CornerTradeGeometry.mixed_odd hε hη (odd_old_remains hε hη hp.1 he hm odd row) he hm odd row

theorem mixed_upper {ε η : ℝ} {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (he : Q η patch e i j)
    (hm : Q η patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) (upper : 23/21 < p.1+p.2) :
    n e-2*n m=2*(31/26-(p.1+p.2)) ∧ 2*ThreeSupportOld.tau (p.1+p.2) ≤ 2*b m-b e :=
  CornerTradeGeometry.mixed_upper hε hη (odd_old_remains hε hη hp.1 he hm odd row) he hm odd row upper

theorem mixed_zero {ε η : ℝ} {patch : Pt → Prop} {p e m : Pt} {u v : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (he : Q η patch e 0 0)
    (hm : Q η patch m u v) (row : ModRow p (lift m u v) (lift e 0 0)) :
    2*a m<a e := by
  obtain ⟨k,l,ks,ls,fx,fy⟩ := toBase (P_unit hp) (CornerTradeGeometry.Q_lift_unit he) hm.1.1 row
  obtain ⟨eX,ex,eY,ey⟩ := CornerTradeGeometry.strip_box hη he.1
  obtain ⟨mX,mx,mY,my⟩ := CornerTradeGeometry.strip_box hη hm.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := old_subset hp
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

#print axioms old_old_no_new
#print axioms rectangle_subset
#print axioms mixed_odd
#print axioms mixed_upper
#print axioms mixed_zero
#print axioms measurable_P
end CornerTriangleGeometry
