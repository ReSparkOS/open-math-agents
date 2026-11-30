import ThreeSupportGeometry
import ThreeSupportOld
import InteriorPoleRank
import ThreeSupportUpper

/-! A bounded midpoint height with an interior pole and two level-dependent old boundaries. -/
namespace ThreeSupportTile
open ThreeSupportGeometry
open RefinedTileHeight (chord energy basePoint baseCoord)
open private base_coord_lift sq_one reverse_row from RefinedTileHeight
noncomputable section

def tile (ε η : ℝ) (patch : Pt → Prop) (p : Pt) : Prop :=
  P ε p ∨ ∃ w i j, Q η patch w i j ∧ p=lift w i j

def shoulder (x : ℝ) : ℝ := max (167/546) (max
  (167/546+(x-1532016631/14691403734)/(47963977/49970761))
  (max (167/546+(x-388181893/3765904898)/(37535697/38427601))
       (167/546+(x-62759695/610485414)/(2045125/2076481))))

def roof (x : ℝ) : ℝ := min (8/13-x) (min (110/273) (shoulder x))

def scorePatch (u t : ℝ) (w : Pt) : Prop :=
  (1+t)*roof (a w/2)*(771/1274+u-a w) < n w*(771/1274+u-a w/2)

private theorem shoulder_bound {v x : ℝ} (h : v<167/546 ∨ left v<x) : v≤shoulder x := by
  unfold shoulder
  simp only [le_max_iff]
  rcases h with h|h
  · exact Or.inl h.le
  · simp only [left,min_lt_iff] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem tile_unit {ε η : ℝ} {patch : Pt → Prop} (p : Pt) (hp : tile ε η patch p) :
    unitOpen p := by
  rcases hp with h | ⟨w,i,j,h,rfl⟩
  · exact h.1
  · exact Q_lift_unit h

private theorem old_meas (ε : ℝ) : MeasurableSet {p : Pt | P ε p} := by
  simp only [P,ThreeSupportOld.oldCases,ThreeSupportOld.tau,RefinedRowGeometry.unitOpen,
    Set.ofPred_and, Set.ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals apply measurableSet_lt <;> fun_prop

theorem measurable_scorePatch (u t : ℝ) : MeasurableSet {w : Pt | scorePatch u t w} := by
  unfold scorePatch roof shoulder a RefinedRowGeometry.a n
  apply measurableSet_lt <;> fun_prop

private def decode (p : Pt) (i j : ℤ) : Pt := (2*p.1-i,2*p.2-j)
private theorem decode_lift (w : Pt) (i j : ℤ) : decode (lift w i j) i j=w := by
  apply Prod.ext <;> dsimp [decode,lift,RefinedRowGeometry.lift] <;> ring
private theorem lift_decode (p : Pt) (i j : ℤ) : lift (decode p i j) i j=p := by
  apply Prod.ext <;> dsimp [decode,lift,RefinedRowGeometry.lift] <;> ring

theorem tile_measurable (ε η : ℝ) {patch : Pt → Prop} (hp : MeasurableSet {w | patch w}) :
    MeasurableSet {p | tile ε η patch p} := by
  have branch (i j : ℤ) : MeasurableSet {p : Pt | Q η patch (decode p i j) i j} := by
    have de : Measurable (fun p : Pt => decode p i j) := by unfold decode; fun_prop
    have qset : MeasurableSet {w : Pt | Q η patch w i j} := by
      simp only [Q,strip,lowGuard,unitOpen,RefinedRowGeometry.unitOpen,left,n,a,RefinedRowGeometry.a,Set.ofPred_and,Set.ofPred_or]
      repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
      all_goals first | exact hp | exact MeasurableSet.const _ | apply measurableSet_lt <;> fun_prop
    exact de qset
  have phys (p : Pt) (i j : ℤ) :
      Q η patch (decode p i j) i j ↔ ∃ w, Q η patch w i j ∧ p=lift w i j := by
    constructor
    · exact fun h => ⟨_,h,(lift_decode p i j).symm⟩
    · rintro ⟨w,h,rfl⟩
      rwa [decode_lift]
  have iden : {p | tile ε η patch p} =
      {p | P ε p} ∪ ({p | Q η patch (decode p 1 0) 1 0} ∪
      ({p | Q η patch (decode p 0 1) 0 1} ∪ {p | Q η patch (decode p 0 0) 0 0})) := by
    ext p
    change (P ε p ∨ _) ↔ P ε p ∨ _ ∨ _ ∨ _
    simp only [phys]
    constructor
    · rintro (h | ⟨w,i,j,h,hp⟩)
      · exact Or.inl h
      · rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
        · exact Or.inr (Or.inl ⟨w,h,hp⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨w,h,hp⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w,h,hp⟩))
    · rintro (h | ⟨w,h,hp⟩ | ⟨w,h,hp⟩ | ⟨w,h,hp⟩)
      · exact Or.inl h
      all_goals exact Or.inr ⟨w,_,_,h,hp⟩
  rw [iden]
  exact (old_meas ε).union ((branch 1 0).union ((branch 0 1).union (branch 0 0)))

private theorem box_energy {p : Pt} (h : unitOpen p) : 0≤energy p ∧ energy p≤1 := by
  unfold energy
  have first := sq_one (show -1 ≤ p.1 by linarith [h.1]) h.2.1.le
  have second := sq_one (show -1 ≤ p.2 by linarith [h.2.2.1]) h.2.2.2.le
  exact ⟨by positivity,by linarith only [first,second]⟩

private theorem box_chord {p q : Pt} (h : unitOpen p) (g : unitOpen q) : chord p q≤2 := by
  unfold chord
  linarith only [sq_one (show -1 ≤ p.1-q.1 by linarith [h.1,g.2.1])
                        (show p.1-q.1 ≤ 1 by linarith [h.2.1,g.1]),
    sq_one (show -1 ≤ p.2-q.2 by linarith [h.2.2.1,g.2.2.2])
           (show p.2-q.2 ≤ 1 by linarith [h.2.2.2,g.2.2.1])]

private theorem strip_values {η : ℝ} {w : Pt} (h : strip η w) :
    η≤n w ∧ n w≤110/273 ∧ 0≤a w ∧ a w+n w≤8/13 := by
  refine ⟨h.2.1.le,h.2.2.1.le,?_,?_⟩
  · unfold a RefinedRowGeometry.a; linarith [h.1.2.1]
  · unfold a RefinedRowGeometry.a n; linarith [h.1.2.2.2]

/-- The base patch can be any measurable subset satisfying the score inequality. -/
theorem admissible {ε η u t : ℝ} {patch : Pt → Prop}
    (ep : 0<ε) (eu : ε<1/48) (ηp : 0<η) (up : 0<u) (tp : 0<t)
    (small : t*(771/1274+u)≤u) (inside : u≤1/98) (hpatch : MeasurableSet {w | patch w})
    (hmargin : ∀ w, strip η w → patch w → scorePatch u t w) :
    MeasurableSet {p | tile ε η patch p} ∧ ∃ (H : Pt → ℝ) (B : ℝ), Measurable H ∧
      (∀ p, tile ε η patch p → 0≤H p ∧ H p≤B) ∧
      (∀ x y z, tile ε η patch x → tile ε η patch y → tile ε η patch z → ModRow x y z →
        chord x z ≤ H x+H z-2*H y) := by
  classical
  let C := (771/1274:ℝ)+u
  have LC : 1/2<C := by dsimp [C]; linarith
  have Cp : 0<C := by linarith
  have phys : C≤8/13 := by dsimp [C]; linarith only [inside]
  obtain ⟨k,scale⟩ := CriticalCutRank.choose_power LC Cp tp
  let J (w : Pt) := CriticalCutRank.rank k C (n w) (a w)
  let jmin := (C-1/2)*(η/C)^k
  let jmax := C*(1/(C-1/2))^k
  have floorpos : 0<jmin := mul_pos (sub_pos.mpr LC) (pow_pos (div_pos ηp Cp) _)
  have bounds {w : Pt} (h : strip η w) : jmin≤J w ∧ J w≤jmax := by
    obtain ⟨hn,hN,ha,_⟩ := strip_values h
    exact InteriorPoleRank.box_bounds k LC Cp ηp.le hn (by linarith) ha h.2.2.2.1.le
  have mixedrank {p e m : Pt} {i j v w : ℤ} (hp : P ε p) (he : Q η patch e i j)
      (hm : Q η patch m v w) (row : ModRow p (lift m v w) (lift e i j)) :
      (5/2)*J m≤J e := by
    obtain ⟨mn,mN,ma,ms⟩ := strip_values hm.1
    obtain ⟨en,_,ea,es⟩ := strip_values he.1
    have mcap := hm.1.2.2.2.1
    have ecap := he.1.2.2.2.1
    apply CriticalCutRank.amplification LC Cp tp.le (ηp.le.trans mn) ⟨ma,mcap.le⟩ ecap.le scale
    by_cases odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)
    · obtain ⟨double,mode⟩ := mixed_odd ep.le ηp.le hp he hm odd row
      have pos := ηp.le.trans mn
      have root : n m*(771/1274-a e) ≤ n e*(771/1274-a m) := by
        rcases mode with high | ⟨adv,low⟩
        · exact ThreeSupportUpper.root ep.le (old_subset hp) high he.1.1 hm.1.1 ecap mcap
            (ηp.le.trans en) pos (mN.trans (by norm_num)) odd row
        · have core : n m*(771/1274-a e) ≤ (53/273+2*n m)*(771/1274-a m) := by
            rcases hm.1.2.2.2.2.2 with impossible | simple | ⟨tall,improved⟩
            · exact (not_lt_of_ge low.le impossible).elim
            · nlinarith only [simple,mul_nonneg pos ea]
            · have lower : left (53/273+2*n m) ≤ a e := by
                rcases he.1.2.2.2.2.1 with lo | sl
                · linarith only [lo,tall,adv]
                · exact (left_mono adv.le).trans sl.le
              nlinarith only [improved,mul_le_mul_of_nonneg_left lower pos]
          exact core.trans (mul_le_mul_of_nonneg_right adv.le (by linarith only [mcap]))
      have scaled : (1+t)*(C-a e) ≤ (771/1274-a e)+2*u := by
        dsimp [C]; nlinarith only [small,mul_nonneg tp.le ea]
      dsimp [C] at scaled ⊢
      nlinarith only [root,mul_le_mul_of_nonneg_left scaled pos,mul_le_mul_of_nonneg_right double.le up.le]
    · rcases he.2 with o | o | ⟨rfl,rfl,patchmem⟩
      · exact (odd (Or.inl o)).elim
      · exact (odd (Or.inr o)).elim
      · have sep := mixed_zero ep.le ηp.le hp he hm row
        have patch := le_of_lt (hmargin e he.1 patchmem)
        change (1+t)*roof (a e/2)*(C-a e) ≤ n e*(C-a e/2) at patch
        unfold roof at patch
        by_cases physical : 8/13-a e/2 ≤ min (110/273) (shoulder (a e/2))
        · rw [min_eq_left physical] at patch
          exact InteriorPoleRank.physical_roof phys (by linarith only [sep]) (by linarith only [ms]) tp.le
            (by linarith) (by linarith) patch
        · rw [min_eq_right (le_of_not_ge physical)] at patch
          have mid_bound : n m ≤ min (110/273) (shoulder (a e/2)) := by
            refine le_min mN (shoulder_bound ?_)
            rcases hm.1.2.2.2.2.1 with lo | sl
            · exact Or.inl lo
            · exact Or.inr (by linarith only [sl,sep])
          exact CriticalCutRank.zero_margin tp.le (ηp.le.trans en) (by linarith) mid_bound sep.le patch
  let M := ThreeSupportOld.M ε
  have mpos : 0≤M := by dsimp [M,ThreeSupportOld.M,ParametricSlantOld.M]; positivity
  let A := 2*M+3
  let D := 2*(A+5)/jmin
  have dp : 0≤D := div_nonneg (by dsimp [A]; linarith) floorpos.le
  have paid : D*jmin=2*(A+5) := div_mul_cancel₀ _ floorpos.ne'
  let G (w : Pt) := A+D*J w+energy w
  let H (p : Pt) := if P ε p then ThreeSupportOld.oldHeight ε p else G (basePoint p)
  have old {p : Pt} (hp : P ε p) : H p=ThreeSupportOld.oldHeight ε p := if_pos hp
  have newh {w : Pt} {i j : ℤ} (hq : Q η patch w i j) : H (lift w i j)=G w := by
    have out : ¬P ε (lift w i j) := fun hp => P_lift_disjoint ηp.le hp hq rfl
    have tags := Q_tag_bounds hq
    have b₁ := base_coord_lift w.1 i ⟨hq.1.1.1,hq.1.1.2.1⟩ tags.1
    have b₂ := base_coord_lift w.2 j hq.1.1.2.2 tags.2
    change (if P ε (lift w i j) then _ else _) = _
    rw [if_neg out]
    exact congrArg G (Prod.ext b₁ b₂)
  have gb {w : Pt} (hq : strip η w) : A≤G w ∧ G w≤A+D*jmax+1 := by
    obtain ⟨lo,hi⟩ := bounds hq
    obtain ⟨e0,e1⟩ := box_energy hq.1
    dsimp only [G]
    constructor
    · linarith only [mul_nonneg dp (floorpos.le.trans lo),e0]
    · linarith only [mul_le_mul_of_nonneg_left hi dp,e1]
  have bound (p : Pt) (h : tile ε η patch p) : 0≤H p ∧ H p≤max M (A+D*jmax+1) := by
    rcases h with hp | ⟨w,i,j,hq,rfl⟩
    · rw [old hp]
      have hb := ThreeSupportOld.old_bounds p (old_subset hp)
      exact ⟨hb.1,hb.2.trans (le_max_left _ _)⟩
    · rw [newh hq]
      exact ⟨(by dsimp [A]; linarith : 0≤A).trans (gb hq.1).1,(gb hq.1).2.trans (le_max_right _ _)⟩
  have allnew {x y z : Pt} {i j s v b c : ℤ} (hx : Q η patch x i j)
      (hy : Q η patch y s v) (hz : Q η patch z b c)
      (row : ModRow (lift x i j) (lift y s v) (lift z b c)) :
      chord (lift x i j) (lift z b c) ≤ G x+G z-2*G y := by
    obtain ⟨fx,fy,hi,hj⟩ := all_new_midpoint ηp.le hx hy hz row
    subst b; subst c
    have iden : energy x+energy z-2*energy y=chord (lift x i j) (lift z i j) := by
      dsimp only [energy,chord,lift,RefinedRowGeometry.lift]
      rw [show y.1=(x.1+z.1)/2 by linarith,show y.2=(x.2+z.2)/2 by linarith]
      ring
    have xs := hx.1.2.2.2.1
    obtain ⟨xn,_,_,_⟩ := strip_values hx.1
    have zs := hz.1.2.2.2.1
    obtain ⟨zn,_,_,_⟩ := strip_values hz.1
    have r := CriticalCutRank.midpoint k (C:=C) (ηp.le.trans xn) (ηp.le.trans zn)
      (by linarith : a x<C) (by linarith : a z<C)
    have ny : n y=(n x+n z)/2 := by unfold n; linarith
    have ay : a y=(a x+a z)/2 := by unfold a RefinedRowGeometry.a; linarith
    rw [←ny,←ay] at r
    change 2*J y≤J x+J z at r
    dsimp only [G]
    linarith only [iden,mul_le_mul_of_nonneg_left r dp]
  have mix {p e m : Pt} {i j v w : ℤ} (hp : P ε p) (he : Q η patch e i j)
      (hm : Q η patch m v w) (row : ModRow p (lift m v w) (lift e i j)) :
      3≤G e-2*G m := by
    have r := mixedrank hp he hm row
    have r' : jmin≤2*(J e-2*J m) := by linarith only [r,(bounds hm.1).1]
    have sm := mul_le_mul_of_nonneg_left r' dp
    rw [paid] at sm
    dsimp only [G]
    nlinarith only [sm,(box_energy he.1.1).1,(box_energy hm.1.1).2]
  have mbase : Measurable baseCoord := by
    unfold baseCoord
    apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
  have gmeas : Measurable G := by
    dsimp only [G,J,CriticalCutRank.rank,n,a,RefinedRowGeometry.a,energy]
    fun_prop
  have hmeas : Measurable H := Measurable.ite (old_meas ε)
    (ThreeSupportOld.measurable_oldHeight ε)
    (gmeas.comp ((mbase.comp measurable_fst).prodMk (mbase.comp measurable_snd)))
  refine ⟨tile_measurable ε η hpatch,H,_,hmeas,bound,?_⟩
  intro x y z hx hy hz row
  have diam := box_chord (tile_unit _ hx) (tile_unit _ hz)
  rcases hy with yo | ⟨m,v,w,hm,rfl⟩
  · rw [old yo]
    have by' := (ThreeSupportOld.old_bounds y (old_subset yo)).2
    change _≤M at by'
    rcases hx with xo | ⟨x,i,j,hx,rfl⟩
    · rw [old xo]
      rcases hz with zo | ⟨e,i,j,he,rfl⟩
      · rw [old zo]; exact ThreeSupportOld.old_gain ep eu (old_subset xo) (old_subset yo) (old_subset zo) row
      · rw [newh he]
        have low := (gb he.1).1
        dsimp [A] at low
        linarith only [diam,low,(ThreeSupportOld.old_bounds x (old_subset xo)).1,by']
    · rw [newh hx]
      have low := (gb hx.1).1
      dsimp [A] at low
      linarith only [diam,low,(bound z hz).1,by']
  · rw [newh hm]
    rcases hx with xo | ⟨x,i,j,hx,rfl⟩
    · rw [old xo]
      rcases hz with zo | ⟨e,i,j,he,rfl⟩
      · exact False.elim (old_old_no_new ep.le ηp.le xo zo hm row)
      · rw [newh he]
        linarith only [diam,mix xo he hm row,(ThreeSupportOld.old_bounds x (old_subset xo)).1]
    · rw [newh hx]
      rcases hz with zo | ⟨e,k,l,he,rfl⟩
      · rw [old zo]
        linarith only [diam,mix zo hx hm (reverse_row row),(ThreeSupportOld.old_bounds z (old_subset zo)).1]
      · rw [newh he]; exact allnew hx hm he row

theorem admissible_scorePatch {ε η u t : ℝ} (ep : 0<ε) (eu : ε<1/48) (ηp : 0<η)
    (up : 0<u) (tp : 0<t) (small : t*(771/1274+u)≤u) (inside : u≤1/98) :
    MeasurableSet {p | tile ε η (scorePatch u t) p} ∧
    ∃ (H : Pt → ℝ) (B : ℝ), Measurable H ∧
      (∀ p, tile ε η (scorePatch u t) p → 0≤H p ∧ H p≤B) ∧
      (∀ x y z, tile ε η (scorePatch u t) x → tile ε η (scorePatch u t) y →
        tile ε η (scorePatch u t) z → ModRow x y z → chord x z ≤ H x+H z-2*H y) :=
  admissible ep eu ηp up tp small inside (measurable_scorePatch u t) (fun _ _ h => h)

#print axioms admissible
#print axioms admissible_scorePatch
end
end ThreeSupportTile
