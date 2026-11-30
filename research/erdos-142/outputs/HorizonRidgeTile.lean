import HorizonRidgeGeometry
import ThreeSupportTile
import PlanarTileIntegerBound

/-! A bounded physical height and a direct integer transfer for every
member of the nearby flat-wall parameter box, given a verified area. -/
namespace HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (chord energy basePoint baseCoord)
open private base_coord_lift reverse_row from RefinedTileHeight
open private box_energy box_chord decode decode_lift lift_decode from ThreeSupportTile
noncomputable section
variable {f : Data}

theorem tile_unit {patch : Pt → Prop} (p : Pt) (hp : f.tile patch p) :
    unitOpen p := by
  rcases hp with h | ⟨w,i,j,h,rfl⟩
  · exact h.1
  · exact Q_lift_unit h

theorem tile_measurable {patch : Pt → Prop} (hp : MeasurableSet {w | patch w}) :
    MeasurableSet {p | f.tile patch p} := by
  have branch (i j : ℤ) : MeasurableSet {p : Pt | f.Q patch (decode p i j) i j} := by
    have de : Measurable (fun p : Pt => decode p i j) := by unfold decode; fun_prop
    have qset : MeasurableSet {w : Pt | f.Q patch w i j} := by
      by_cases odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)
      · simpa only [Q,or_assoc,← or_assoc,odd,true_or,and_true] using f.measurable_strip
      · by_cases zer : i=0 ∧ j=0
        · obtain ⟨rfl,rfl⟩ := zer
          simpa [Q,Set.ofPred_and] using f.measurable_strip.inter hp
        · have empty : {w : Pt | f.Q patch w i j} = ∅ := by
            ext w
            simp only [Q,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
            tauto
          rw [empty]
          exact MeasurableSet.empty
    exact de qset
  have phys (p : Pt) (i j : ℤ) :
      f.Q patch (decode p i j) i j ↔ ∃ w, f.Q patch w i j ∧ p=lift w i j := by
    constructor
    · exact fun h => ⟨_,h,(lift_decode p i j).symm⟩
    · rintro ⟨w,h,rfl⟩
      rwa [decode_lift]
  have iden : {p | f.tile patch p} =
      {p | f.P p} ∪ ({p | f.Q patch (decode p 1 0) 1 0} ∪
      ({p | f.Q patch (decode p 0 1) 0 1} ∪ {p | f.Q patch (decode p 0 0) 0 0})) := by
    ext p
    change (f.P p ∨ _) ↔ f.P p ∨ _ ∨ _ ∨ _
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
  exact (f.measurable_P).union ((branch 1 0).union ((branch 0 1).union (branch 0 0)))

private theorem strip_values {w : Pt} (h : f.strip w) :
    f.e≤f.n w ∧ f.n w≤f.H ∧ 0≤a w ∧ a w+f.n w≤f.L := by
  refine ⟨h.2.1.le,h.2.2.1.le,?_,?_⟩
  · unfold a RefinedRowGeometry.a; linarith [h.1.2.1]
  · unfold a RefinedRowGeometry.a n; linarith [h.1.2.2.2]

theorem admissible {patch : Pt → Prop} (hpatch : MeasurableSet {w | patch w})
    (hmargin : ∀ w, f.strip w → patch w → f.scorePatch w) :
    MeasurableSet {p | f.tile patch p} ∧ ∃ (H : Pt → ℝ) (B : ℝ), Measurable H ∧
      (∀ p, f.tile patch p → 0≤H p ∧ H p≤B) ∧
      (∀ x y z, f.tile patch x → f.tile patch y → f.tile patch z → ModRow x y z →
        chord x z ≤ H x+H z-2*H y) := by
  classical
  have ep : 0<f.e := f.epos
  have LC : 1/2<f.C := by dsimp [C]; linarith only [f.ehi,f.Llo]
  have Cp : 0<f.C := by linarith only [LC]
  have phys : f.C≤f.L := by dsimp [C]; linarith only [f.epos]
  obtain ⟨k,scale⟩ := CriticalCutRank.choose_power LC Cp ep
  let J (w : Pt) := CriticalCutRank.rank k f.C (f.n w) (a w)
  let jmin := (f.C-1/2)*(f.e/f.C)^k
  let jmax := f.C*(1/(f.C-1/2))^k
  have floorpos : 0<jmin := mul_pos (sub_pos.mpr LC) (pow_pos (div_pos ep Cp) _)
  have bounds {w : Pt} (h : f.strip w) : jmin≤J w ∧ J w≤jmax := by
    obtain ⟨hn,hN,ha,_⟩ := strip_values h
    have hUpper : f.H<1 := by dsimp [Data.H,Data.h,V]; linarith only [f.Lhi]
    exact InteriorPoleRank.box_bounds k LC Cp ep.le hn (by linarith) ha h.2.2.2.1.le
  have mixedrank {p e m : Pt} {i j v w : ℤ} (hp : f.P p) (he : f.Q patch e i j)
      (hm : f.Q patch m v w) (row : ModRow p (lift m v w) (lift e i j)) :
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
        change (1+f.e)*f.roof (a e/2)*(f.C-a e) ≤ f.n e*(f.C-a e/2) at patch
        unfold roof at patch
        by_cases physical : f.L-a e/2 ≤ min (f.H) (f.shoulder (a e/2))
        · rw [min_eq_left physical] at patch
          exact InteriorPoleRank.physical_roof phys (by linarith only [sep]) (by linarith only [ms]) ep.le
            (by linarith) (by linarith) patch
        · rw [min_eq_right (le_of_not_ge physical)] at patch
          have mid_bound : f.n m ≤ min (f.H) (f.shoulder (a e/2)) := by
            refine le_min mN ?_
            unfold shoulder
            rcases hm.1.2.2.2.2 with lo | sl
            · exact lo.le.trans (le_max_left _ _)
            · apply le_trans _ (le_max_right _ _)
              linarith only [sl,sep]
          exact CriticalCutRank.zero_margin ep.le (ep.le.trans en) (by linarith) mid_bound sep.le patch
  let M := ParametricSlantOld.M f.e
  have mpos : 0≤M := by dsimp [M,ParametricSlantOld.M]; positivity
  let A := 2*M+3
  let D := 2*(A+5)/jmin
  have dp : 0≤D := div_nonneg (by dsimp [A]; linarith) floorpos.le
  have paid : D*jmin=2*(A+5) := div_mul_cancel₀ _ floorpos.ne'
  let G (w : Pt) := A+D*J w+energy w
  let H (p : Pt) := if f.P p then ParametricSlantOld.oldHeight f.e p else G (basePoint p)
  have old {p : Pt} (hp : f.P p) : H p=ParametricSlantOld.oldHeight f.e p := if_pos hp
  have newh {w : Pt} {i j : ℤ} (hq : f.Q patch w i j) : H (lift w i j)=G w := by
    have out : ¬f.P (lift w i j) := fun hp => P_lift_disjoint hp hq rfl
    have tags := Q_tag_bounds hq
    have b₁ := base_coord_lift w.1 i ⟨hq.1.1.1,hq.1.1.2.1⟩ tags.1
    have b₂ := base_coord_lift w.2 j hq.1.1.2.2 tags.2
    change (if f.P (lift w i j) then _ else _) = _
    rw [if_neg out]
    exact congrArg G (Prod.ext b₁ b₂)
  have gb {w : Pt} (hq : f.strip w) : A≤G w ∧ G w≤A+D*jmax+1 := by
    obtain ⟨lo,hi⟩ := bounds hq
    obtain ⟨e0,e1⟩ := box_energy hq.1
    dsimp only [G]
    constructor
    · linarith only [mul_nonneg dp (floorpos.le.trans lo),e0]
    · linarith only [mul_le_mul_of_nonneg_left hi dp,e1]
  have bound (p : Pt) (h : f.tile patch p) : 0≤H p ∧ H p≤max M (A+D*jmax+1) := by
    rcases h with hp | ⟨w,i,j,hq,rfl⟩
    · rw [old hp]
      have hb := f.old_bounds p hp
      exact ⟨hb.1,hb.2.trans (le_max_left _ _)⟩
    · rw [newh hq]
      exact ⟨(by dsimp [A]; linarith : 0≤A).trans (gb hq.1).1,(gb hq.1).2.trans (le_max_right _ _)⟩
  have allnew {x y z : Pt} {i j s v b c : ℤ} (hx : f.Q patch x i j)
      (hy : f.Q patch y s v) (hz : f.Q patch z b c)
      (row : ModRow (lift x i j) (lift y s v) (lift z b c)) :
      chord (lift x i j) (lift z b c) ≤ G x+G z-2*G y := by
    obtain ⟨fx,fy,hi,hj⟩ := all_new_midpoint hx hy hz row
    subst b; subst c
    have iden : energy x+energy z-2*energy y=chord (lift x i j) (lift z i j) := by
      dsimp only [energy,chord,RefinedRowGeometry.lift]
      rw [show y.1=(x.1+z.1)/2 by linarith,show y.2=(x.2+z.2)/2 by linarith]
      ring
    have xs := hx.1.2.2.2.1
    obtain ⟨xn,_,_,_⟩ := strip_values hx.1
    have zs := hz.1.2.2.2.1
    obtain ⟨zn,_,_,_⟩ := strip_values hz.1
    have r := CriticalCutRank.midpoint k (C:=f.C) (ep.le.trans xn) (ep.le.trans zn)
      (by linarith : a x<f.C) (by linarith : a z<f.C)
    have ny : f.n y=(f.n x+f.n z)/2 := by unfold n; linarith
    have ay : a y=(a x+a z)/2 := by unfold a RefinedRowGeometry.a; linarith
    rw [←ny,←ay] at r
    change 2*J y≤J x+J z at r
    dsimp only [G]
    linarith only [iden,mul_le_mul_of_nonneg_left r dp]
  have mix {p e m : Pt} {i j v w : ℤ} (hp : f.P p) (he : f.Q patch e i j)
      (hm : f.Q patch m v w) (row : ModRow p (lift m v w) (lift e i j)) :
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
  have hmeas : Measurable H := Measurable.ite (f.measurable_P)
    (ParametricSlantOld.measurable_oldHeight f.e)
    (gmeas.comp ((mbase.comp measurable_fst).prodMk (mbase.comp measurable_snd)))
  refine ⟨tile_measurable hpatch,H,_,hmeas,bound,?_⟩
  intro x y z hx hy hz row
  have diam := box_chord (tile_unit _ hx) (tile_unit _ hz)
  rcases hy with yo | ⟨m,v,w,hm,rfl⟩
  · rw [old yo]
    have by' := (f.old_bounds y yo).2
    change _≤M at by'
    rcases hx with xo | ⟨x,i,j,hx,rfl⟩
    · rw [old xo]
      rcases hz with zo | ⟨e,i,j,he,rfl⟩
      · rw [old zo]; exact f.old_gain xo yo zo row
      · rw [newh he]
        have low := (gb he.1).1
        dsimp [A] at low
        linarith only [diam,low,(f.old_bounds x xo).1,by']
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
        linarith only [diam,mix xo he hm row,(f.old_bounds x xo).1]
    · rw [newh hx]
      rcases hz with zo | ⟨e,k,l,he,rfl⟩
      · rw [old zo]
        linarith only [diam,mix zo hx hm (reverse_row row),(f.old_bounds z zo).1]
      · rw [newh he]; exact allnew hx hm he row

theorem admissible_scorePatch :
    MeasurableSet {p | f.tile f.scorePatch p} ∧ ∃ (H : Pt → ℝ) (B : ℝ), Measurable H ∧
      (∀ p, f.tile f.scorePatch p → 0≤H p ∧ H p≤B) ∧
      (∀ x y z, f.tile f.scorePatch x → f.tile f.scorePatch y → f.tile f.scorePatch z → ModRow x y z →
        chord x z ≤ H x+H z-2*H y) :=
  admissible f.measurable_scorePatch (fun _ _ h => h)

/-- Any certified mass lower bound for any one member yields its integer theorem. -/
theorem transfer (f : Data) {θ : ℝ} (hpos : 0<θ) (hlt : θ<1)
    (mass : θ≤MeasureTheory.volume.real {p | f.tile f.scorePatch p})
    (err : ℝ) (herr : 0<err) :
    ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient θ+err)*
      Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨hm,H,B,meas,bnd,gain⟩ := admissible_scorePatch (f:=f)
  exact PlanarTileIntegerBound.eventual_lower_bound hm tile_unit meas bnd gain hpos hlt mass err herr

#print axioms transfer

#print axioms admissible
#print axioms admissible_scorePatch
end
end HorizonRidgeParameters.Data
