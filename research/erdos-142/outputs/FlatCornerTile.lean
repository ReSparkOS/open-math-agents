import FlatCornerGeometry
import FlatCornerFootprint
import FlatCornerOld
import ThreeSupportTile

/-! A bounded midpoint height for the constant-wall tile at fixed positive trim. -/
namespace FlatCornerTile
open FlatCornerGeometry
open RefinedTileHeight (chord energy basePoint baseCoord)
open private base_coord_lift reverse_row from RefinedTileHeight
open private box_energy box_chord decode decode_lift lift_decode from ThreeSupportTile
noncomputable section

theorem tile_unit {patch : Pt → Prop} (p : Pt) (hp : tile patch p) :
    unitOpen p := by
  rcases hp with h | ⟨w,i,j,h,rfl⟩
  · exact P_unit h
  · exact Q_lift_unit h

theorem tile_measurable {patch : Pt → Prop} (hp : MeasurableSet {w | patch w}) :
    MeasurableSet {p | tile patch p} := by
  have branch (i j : ℤ) : MeasurableSet {p : Pt | Q patch (decode p i j) i j} := by
    have de : Measurable (fun p : Pt => decode p i j) := by unfold decode; fun_prop
    have qset : MeasurableSet {w : Pt | Q patch w i j} := by
      by_cases odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)
      · simpa only [Q,or_assoc,← or_assoc,odd,true_or,and_true] using measurable_strip
      · by_cases zer : i=0 ∧ j=0
        · obtain ⟨rfl,rfl⟩ := zer
          simpa [Q,Set.ofPred_and] using measurable_strip.inter hp
        · have empty : {w : Pt | Q patch w i j} = ∅ := by
            ext w
            simp only [Q,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
            tauto
          rw [empty]
          exact MeasurableSet.empty
    exact de qset
  have phys (p : Pt) (i j : ℤ) :
      Q patch (decode p i j) i j ↔ ∃ w, Q patch w i j ∧ p=lift w i j := by
    constructor
    · exact fun h => ⟨_,h,(lift_decode p i j).symm⟩
    · rintro ⟨w,h,rfl⟩
      rwa [decode_lift]
  have iden : {p | tile patch p} =
      {p | P p} ∪ ({p | Q patch (decode p 1 0) 1 0} ∪
      ({p | Q patch (decode p 0 1) 0 1} ∪ {p | Q patch (decode p 0 0) 0 0})) := by
    ext p
    change (P p ∨ _) ↔ P p ∨ _ ∨ _ ∨ _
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
  exact (measurable_P).union ((branch 1 0).union ((branch 0 1).union (branch 0 0)))

private theorem strip_values {w : Pt} (h : strip w) :
    ε≤n w ∧ n w≤3/8 ∧ 0≤a w ∧ a w+n w≤7/12 := by
  refine ⟨h.2.1.le,h.2.2.1.le,?_,?_⟩
  · unfold a RefinedRowGeometry.a; linarith [h.1.2.1]
  · unfold a RefinedRowGeometry.a n; linarith [h.1.2.2.2]

theorem admissible {patch : Pt → Prop} (hpatch : MeasurableSet {w | patch w})
    (hmargin : ∀ w, strip w → patch w → scorePatch w) :
    MeasurableSet {p | tile patch p} ∧ ∃ (H : Pt → ℝ) (B : ℝ), Measurable H ∧
      (∀ p, tile patch p → 0≤H p ∧ H p≤B) ∧
      (∀ x y z, tile patch x → tile patch y → tile patch z → ModRow x y z →
        chord x z ≤ H x+H z-2*H y) := by
  classical
  have ep : 0<ε := by norm_num [ε]
  have LC : 1/2<C := by norm_num [C,ε]
  have Cp : 0<C := by norm_num [C,ε]
  have phys : C≤7/12 := by norm_num [C,ε]
  obtain ⟨k,scale⟩ := CriticalCutRank.choose_power LC Cp ep
  let J (w : Pt) := CriticalCutRank.rank k C (n w) (a w)
  let jmin := (C-1/2)*(ε/C)^k
  let jmax := C*(1/(C-1/2))^k
  have floorpos : 0<jmin := mul_pos (sub_pos.mpr LC) (pow_pos (div_pos ep Cp) _)
  have bounds {w : Pt} (h : strip w) : jmin≤J w ∧ J w≤jmax := by
    obtain ⟨hn,hN,ha,_⟩ := strip_values h
    exact InteriorPoleRank.box_bounds k LC Cp ep.le hn (by linarith) ha h.2.2.2.1.le
  have mixedrank {p e m : Pt} {i j v w : ℤ} (hp : P p) (he : Q patch e i j)
      (hm : Q patch m v w) (row : ModRow p (lift m v w) (lift e i j)) :
      (5/2)*J m≤J e := by
    obtain ⟨mn,mN,ma,ms⟩ := strip_values hm.1
    obtain ⟨en,_,ea,es⟩ := strip_values he.1
    have mcap := hm.1.2.2.2.1
    have ecap := he.1.2.2.2.1
    apply CriticalCutRank.amplification LC Cp ep.le (ep.le.trans mn) ⟨ma,mcap.le⟩ ecap.le scale
    by_cases odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)
    · exact mixed_odd_ratio hp he hm odd row
    · rcases he.2 with o | o | ⟨rfl,rfl,patchmem⟩
      · exact (odd (Or.inl o)).elim
      · exact (odd (Or.inr o)).elim
      · have sep := mixed_zero hp he hm row
        have patch := le_of_lt (hmargin e he.1 patchmem)
        change (1+ε)*roof (a e/2)*(C-a e) ≤ n e*(C-a e/2) at patch
        unfold roof at patch
        by_cases physical : 7/12-a e/2 ≤ min (3/8) (shoulder (a e/2))
        · rw [min_eq_left physical] at patch
          exact InteriorPoleRank.physical_roof phys (by linarith only [sep]) (by linarith only [ms]) ep.le
            (by linarith) (by linarith) patch
        · rw [min_eq_right (le_of_not_ge physical)] at patch
          have mid_bound : n m ≤ min (3/8) (shoulder (a e/2)) := by
            refine le_min mN ?_
            unfold shoulder
            rcases hm.1.2.2.2.2 with lo | sl
            · exact lo.le.trans (le_max_left _ _)
            · apply le_trans _ (le_max_right _ _)
              linarith only [sl,sep]
          exact CriticalCutRank.zero_margin ep.le (ep.le.trans en) (by linarith) mid_bound sep.le patch
  let M := FlatCornerOld.M
  have mpos : 0≤M := by dsimp [M,FlatCornerOld.M,ParametricSlantOld.M]; positivity
  let A := 2*M+3
  let D := 2*(A+5)/jmin
  have dp : 0≤D := div_nonneg (by dsimp [A]; linarith) floorpos.le
  have paid : D*jmin=2*(A+5) := div_mul_cancel₀ _ floorpos.ne'
  let G (w : Pt) := A+D*J w+energy w
  let H (p : Pt) := if P p then FlatCornerOld.oldHeight p else G (basePoint p)
  have old {p : Pt} (hp : P p) : H p=FlatCornerOld.oldHeight p := if_pos hp
  have newh {w : Pt} {i j : ℤ} (hq : Q patch w i j) : H (lift w i j)=G w := by
    have out : ¬P (lift w i j) := fun hp => P_lift_disjoint hp hq rfl
    have tags := Q_tag_bounds hq
    have b₁ := base_coord_lift w.1 i ⟨hq.1.1.1,hq.1.1.2.1⟩ tags.1
    have b₂ := base_coord_lift w.2 j hq.1.1.2.2 tags.2
    change (if P (lift w i j) then _ else _) = _
    rw [if_neg out]
    exact congrArg G (Prod.ext b₁ b₂)
  have gb {w : Pt} (hq : strip w) : A≤G w ∧ G w≤A+D*jmax+1 := by
    obtain ⟨lo,hi⟩ := bounds hq
    obtain ⟨e0,e1⟩ := box_energy hq.1
    dsimp only [G]
    constructor
    · linarith only [mul_nonneg dp (floorpos.le.trans lo),e0]
    · linarith only [mul_le_mul_of_nonneg_left hi dp,e1]
  have bound (p : Pt) (h : tile patch p) : 0≤H p ∧ H p≤max M (A+D*jmax+1) := by
    rcases h with hp | ⟨w,i,j,hq,rfl⟩
    · rw [old hp]
      have hb := FlatCornerOld.old_bounds p hp
      exact ⟨hb.1,hb.2.trans (le_max_left _ _)⟩
    · rw [newh hq]
      exact ⟨(by dsimp [A]; linarith : 0≤A).trans (gb hq.1).1,(gb hq.1).2.trans (le_max_right _ _)⟩
  have allnew {x y z : Pt} {i j s v b c : ℤ} (hx : Q patch x i j)
      (hy : Q patch y s v) (hz : Q patch z b c)
      (row : ModRow (lift x i j) (lift y s v) (lift z b c)) :
      chord (lift x i j) (lift z b c) ≤ G x+G z-2*G y := by
    obtain ⟨fx,fy,hi,hj⟩ := all_new_midpoint hx hy hz row
    subst b; subst c
    have iden : energy x+energy z-2*energy y=chord (lift x i j) (lift z i j) := by
      dsimp only [energy,chord,lift,RefinedRowGeometry.lift]
      rw [show y.1=(x.1+z.1)/2 by linarith,show y.2=(x.2+z.2)/2 by linarith]
      ring
    have xs := hx.1.2.2.2.1
    obtain ⟨xn,_,_,_⟩ := strip_values hx.1
    have zs := hz.1.2.2.2.1
    obtain ⟨zn,_,_,_⟩ := strip_values hz.1
    have r := CriticalCutRank.midpoint k (C:=C) (ep.le.trans xn) (ep.le.trans zn)
      (by linarith : a x<C) (by linarith : a z<C)
    have ny : n y=(n x+n z)/2 := by unfold n; linarith
    have ay : a y=(a x+a z)/2 := by unfold a RefinedRowGeometry.a; linarith
    rw [←ny,←ay] at r
    change 2*J y≤J x+J z at r
    dsimp only [G]
    linarith only [iden,mul_le_mul_of_nonneg_left r dp]
  have mix {p e m : Pt} {i j v w : ℤ} (hp : P p) (he : Q patch e i j)
      (hm : Q patch m v w) (row : ModRow p (lift m v w) (lift e i j)) :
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
  have hmeas : Measurable H := Measurable.ite (measurable_P)
    (ParametricSlantOld.measurable_oldHeight ε)
    (gmeas.comp ((mbase.comp measurable_fst).prodMk (mbase.comp measurable_snd)))
  refine ⟨tile_measurable hpatch,H,_,hmeas,bound,?_⟩
  intro x y z hx hy hz row
  have diam := box_chord (tile_unit _ hx) (tile_unit _ hz)
  rcases hy with yo | ⟨m,v,w,hm,rfl⟩
  · rw [old yo]
    have by' := (FlatCornerOld.old_bounds y yo).2
    change _≤M at by'
    rcases hx with xo | ⟨x,i,j,hx,rfl⟩
    · rw [old xo]
      rcases hz with zo | ⟨e,i,j,he,rfl⟩
      · rw [old zo]; exact FlatCornerOld.old_gain xo yo zo row
      · rw [newh he]
        have low := (gb he.1).1
        dsimp [A] at low
        linarith only [diam,low,(FlatCornerOld.old_bounds x xo).1,by']
    · rw [newh hx]
      have low := (gb hx.1).1
      dsimp [A] at low
      linarith only [diam,low,(bound z hz).1,by']
  · rw [newh hm]
    rcases hx with xo | ⟨x,i,j,hx,rfl⟩
    · rw [old xo]
      rcases hz with zo | ⟨e,i,j,he,rfl⟩
      · exact False.elim (old_old_no_new xo zo hm row)
      · rw [newh he]
        linarith only [diam,mix xo he hm row,(FlatCornerOld.old_bounds x xo).1]
    · rw [newh hx]
      rcases hz with zo | ⟨e,k,l,he,rfl⟩
      · rw [old zo]
        linarith only [diam,mix zo hx hm (reverse_row row),(FlatCornerOld.old_bounds z zo).1]
      · rw [newh he]; exact allnew hx hm he row

theorem admissible_scorePatch :
    MeasurableSet {p | tile scorePatch p} ∧ ∃ (H : Pt → ℝ) (B : ℝ), Measurable H ∧
      (∀ p, tile scorePatch p → 0≤H p ∧ H p≤B) ∧
      (∀ x y z, tile scorePatch x → tile scorePatch y → tile scorePatch z → ModRow x y z →
        chord x z ≤ H x+H z-2*H y) :=
  admissible measurable_scorePatch (fun _ _ h => h)

#print axioms admissible
#print axioms admissible_scorePatch
end
end FlatCornerTile
