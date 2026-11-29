import SevenRowGeometry
import SevenScoreReturns
import RefinedOldHeight

/-! The full two-score height on the seven physical polygons. The inherited
three-cell EHPS height is the explicit, kernel-checked RefinedOldHeight. -/
namespace SevenTileHeight

open RefinedRowGeometry
open RefinedTileHeight (chord energy baseCoord basePoint offset floorR floor_pos)
open SevenRowGeometry (Q7)
noncomputable section

def tile (p : Pt) : Prop := P p ∨ ∃ w i j, Q7 w i j ∧ p = lift w i j
def tileRank (w : Pt) : ℝ := SevenScoreReturns.score (n w) (a w)
def scaleR (M : ℝ) := (offset M+5)/(floorR/2)
def newHeight (M : ℝ) (w : Pt) := offset M + scaleR M * tileRank w + energy w
def height (old : Pt → ℝ) (M : ℝ) (p : Pt) : ℝ := by
  classical exact if P p then old p else newHeight M (basePoint p)

private theorem scale_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ scaleR M := by
  unfold scaleR offset
  exact div_nonneg (by linarith) (half_pos floor_pos).le

private theorem floor_paid (M : ℝ) : scaleR M * (floorR/2) = offset M+5 := by
  unfold scaleR
  exact div_mul_cancel₀ _ (half_pos floor_pos).ne'

private theorem base_coord_lift (x : ℝ) (i : ℤ) (hx : 0 < x ∧ x < 1)
    (hi : 0 ≤ i ∧ i ≤ 1) : baseCoord ((x+i)/2) = x := by
  have tags : i=0 ∨ i=1 := by omega
  rcases tags with rfl | rfl
  · simp only [Int.cast_zero, add_zero, baseCoord]
    rw [if_pos (by linarith [hx.2])]
    ring
  · simp only [Int.cast_one, baseCoord]
    rw [if_neg (by linarith [hx.1])]
    ring

theorem height_old {p : Pt} (old : Pt → ℝ) (M : ℝ) (hp : P p) :
    height old M p = old p := by simp [height,hp]

theorem height_new {w : Pt} {i j : ℤ} (old : Pt → ℝ) (M : ℝ) (hq : Q7 w i j) :
    height old M (lift w i j) = newHeight M w := by
  have out : ¬ P (lift w i j) := fun h => SevenRowGeometry.disjoint_old h hq rfl
  have b := SevenRowGeometry.box hq
  have t := SevenRowGeometry.tags hq
  have first := base_coord_lift w.1 i ⟨by linarith [b.1],b.2.1⟩ t.1
  have second := base_coord_lift w.2 j ⟨by linarith [b.2.2.1],b.2.2.2⟩ t.2
  unfold height
  rw [if_neg out]
  simp only [basePoint,lift,first,second,Prod.mk.eta]

private theorem q_parameters {w : Pt} {i j : ℤ} (h : Q7 w i j) :
    1/60000 ≤ n w ∧ n w ≤ 1/3 ∧ 0 ≤ a w ∧ a w+n w ≤ 1/2 ∧ a w ≤ 1/2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := SevenRowGeometry.parameters h
  exact ⟨h₁,h₂,h₃,h₄,by linarith⟩

private theorem sq_one {x : ℝ} (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : x^2 ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith) (show 0 ≤ 1-x by linarith)]

private theorem energy_bounds {w : Pt} {i j : ℤ} (h : Q7 w i j) :
    0 ≤ energy w ∧ energy w ≤ 1 := by
  have b := SevenRowGeometry.box h
  have first := sq_one (show -1 ≤ w.1 by linarith [b.1]) b.2.1.le
  have second := sq_one (show -1 ≤ w.2 by linarith [b.2.2.1]) b.2.2.2.le
  unfold energy
  exact ⟨by positivity,by linarith only [first,second]⟩

private theorem tile_unit {p : Pt} (h : tile p) : unitOpen p := by
  rcases h with h | ⟨w,i,j,h,rfl⟩
  · exact P_unit h
  · exact SevenRowGeometry.physical_unit h

private theorem chord_le_two {p q : Pt} (hp : tile p) (hq : tile q) : chord p q ≤ 2 := by
  have h := tile_unit hp
  have g := tile_unit hq
  unfold chord
  linarith only [sq_one (show -1 ≤ p.1-q.1 by linarith [h.1,g.2.1])
                        (show p.1-q.1 ≤ 1 by linarith [h.2.1,g.1]),
    sq_one (show -1 ≤ p.2-q.2 by linarith [h.2.2.1,g.2.2.2])
           (show p.2-q.2 ≤ 1 by linarith [h.2.2.2,g.2.2.1])]

private theorem rank_upper {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (hd' : d ≤ 1)
    (bd : x ≤ 16*d) : RefinedPerspectiveRank.rank x d ≤ (16:ℝ)^10000 := by
  have hh := (div_le_iff₀ hd).2 bd
  have hp := pow_le_pow_left₀ (div_nonneg hx hd.le) hh 10000
  unfold RefinedPerspectiveRank.rank
  simpa only [one_mul] using mul_le_mul hd' hp (pow_nonneg (div_nonneg hx hd.le) _)
    (show (0:ℝ)≤1 by norm_num)

private theorem rank_bounds {w : Pt} {i j : ℤ} (h : Q7 w i j) :
    floorR ≤ tileRank w ∧ tileRank w ≤ (16:ℝ)^10000 := by
  obtain ⟨hn,hn',ha,sim,ha'⟩ := q_parameters h
  unfold tileRank SevenScoreReturns.score
  constructor
  · exact (RefinedPerspectiveRank.rank_floor _ _ hn ⟨ha,ha'⟩).trans (le_max_left _ _)
  · apply max_le
    · apply rank_upper <;> linarith
    · apply rank_upper <;> linarith

private theorem new_bounds {M : ℝ} (hM : 0 ≤ M) {w : Pt} {i j : ℤ} (h : Q7 w i j) :
    offset M ≤ newHeight M w ∧
    newHeight M w ≤ offset M + scaleR M*(16:ℝ)^10000+1 := by
  have ranks := rank_bounds h
  have energies := energy_bounds h
  have hs := scale_nonneg hM
  have prod := mul_nonneg hs (floor_pos.le.trans ranks.1)
  have capped := mul_le_mul_of_nonneg_left ranks.2 hs
  unfold newHeight
  exact ⟨by linarith only [prod,energies.1],add_le_add (add_le_add le_rfl capped) energies.2⟩

theorem bounded {old : Pt → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (old_bounds : ∀ p, P p → 0 ≤ old p ∧ old p ≤ M) :
    ∃ B : ℝ, ∀ p, tile p → 0 ≤ height old M p ∧ height old M p ≤ B := by
  refine ⟨max M (offset M+scaleR M*(16:ℝ)^10000+1),?_⟩
  intro p hp
  rcases hp with h | ⟨w,i,j,h,rfl⟩
  · rw [height_old old M h]
    exact ⟨(old_bounds p h).1,(old_bounds p h).2.trans (le_max_left _ _)⟩
  · rw [height_new old M h]
    have t := new_bounds hM h
    exact ⟨le_trans (show 0 ≤ offset M by unfold offset; linarith) t.1,
      t.2.trans (le_max_right _ _)⟩

private theorem rank_mid {x y z u v w : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hu : 0 < u) (hw : 0 < w)
    (mid : x+z=2*y) (den : u+w=2*v) :
    2*RefinedPerspectiveRank.rank y v ≤
      RefinedPerspectiveRank.rank x u + RefinedPerspectiveRank.rank z w := by
  have j := PerspectiveMidpoint.convex_perspective (fun t : ℝ => t^10000)
    (convexOn_pow 10000) x z u w hx hz hu hw
  change (u+w)*((x+z)/(u+w))^10000 ≤ _ at j
  have rat : y/v = (x+z)/(u+w) := by
    rw [mid,den]; field_simp
  unfold RefinedPerspectiveRank.rank
  rw [← mul_assoc,← den,rat]
  exact j

private theorem all_new {x y z : Pt} {i j k l b c : ℤ} {M : ℝ} (hM : 0 ≤ M)
    (hx : Q7 x i j) (hy : Q7 y k l) (hz : Q7 z b c)
    (row : ModRow (lift x i j) (lift y k l) (lift z b c)) :
    chord (lift x i j) (lift z b c) ≤ newHeight M x+newHeight M z-2*newHeight M y := by
  obtain ⟨h₁,h₂,hi,hj⟩ := SevenRowGeometry.all_new hx hy hz row
  subst b
  subst c
  have energy_id : energy x + energy z - 2*energy y = chord (lift x i j) (lift z i j) := by
    unfold energy chord lift
    dsimp only
    rw [show y.1 = (x.1+z.1)/2 by linarith, show y.2 = (x.2+z.2)/2 by linarith]
    ring
  obtain ⟨nx,_,_,sx,ax⟩ := q_parameters hx
  obtain ⟨nz,_,_,sz,az⟩ := q_parameters hz
  have ns : n x+n z=2*n y := by unfold n; linarith
  have as' : a x+a z=2*a y := by unfold a; linarith
  have j₁ := rank_mid (x:=n x) (z:=n z) (u:=9/16-a x) (w:=9/16-a z)
    (v:=9/16-a y) (by linarith) (by linarith) (by linarith) (by linarith) ns (by linarith)
  have j₂ := rank_mid (x:=(7/50)*n x) (z:=(7/50)*n z) (y:=(7/50)*n y)
    (u:=1/50+(1/2-a x-n x)) (v:=1/50+(1/2-a y-n y)) (w:=1/50+(1/2-a z-n z))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have gain : 2*tileRank y ≤ tileRank x+tileRank z := by
    unfold tileRank SevenScoreReturns.score
    rcases le_total (RefinedPerspectiveRank.rank (n y) (9/16-a y))
      (RefinedPerspectiveRank.rank ((7/50)*n y) (1/50+(1/2-a y-n y))) with h | h
    · rw [max_eq_right h]
      exact j₂.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    · rw [max_eq_left h]
      exact j₁.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  have scaled := mul_le_mul_of_nonneg_left gain (scale_nonneg hM)
  unfold newHeight
  linarith only [scaled,energy_id]

private theorem mixed {old : Pt → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {p e m : Pt} {i j u v : ℤ} (hp : P p) (he : Q7 e i j) (hm : Q7 m u v)
    (row : ModRow p (lift m u v) (lift e i j)) (old_pos : 0 ≤ old p) :
    3 ≤ old p + newHeight M e-2*newHeight M m := by
  have relation : (5/2)*tileRank m ≤ tileRank e :=
    SevenScoreReturns.mixed _ _ _ _ (SevenRowGeometry.parameters he)
      (SevenRowGeometry.parameters hm) (SevenRowGeometry.mixed_cases hp he hm row)
  have margin : floorR/2 ≤ tileRank e-2*tileRank m := by
    linarith only [relation,(rank_bounds hm).1]
  have scaled := mul_le_mul_of_nonneg_left margin (scale_nonneg hM)
  rw [floor_paid] at scaled
  unfold newHeight
  linarith only [old_pos,scaled,(energy_bounds he).1,(energy_bounds hm).2]

private theorem reverse_row {x y z : Pt} (h : ModRow x y z) : ModRow z y x := by
  obtain ⟨k,l,h₁,h₂⟩ := h
  exact ⟨k,l,by linarith,by linarith⟩

/-- Every physical modular row in the specified planar union satisfies the
ordinary squared-endpoint-distance inequality, including repeated endpoints. -/
theorem midpoint_gain {old : Pt → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (old_bounds : ∀ p, P p → 0 ≤ old p ∧ old p ≤ M)
    (old_gain : ∀ {x y z}, P x → P y → P z → ModRow x y z →
      chord x z ≤ old x+old z-2*old y)
    {x y z : Pt} (hx : tile x) (hy : tile y) (hz : tile z) (row : ModRow x y z) :
    chord x z ≤ height old M x+height old M z-2*height old M y := by
  have diam := chord_le_two hx hz
  have nonneg := (bounded hM old_bounds).choose_spec
  rcases hy with hyo | ⟨m,u,v,hm,rfl⟩
  · rw [height_old old M hyo]
    rcases hx with hxo | ⟨w,i,j,hw,rfl⟩
    · rw [height_old old M hxo]
      rcases hz with hzo | ⟨e,b,c,he,rfl⟩
      · rw [height_old old M hzo]
        exact old_gain hxo hyo hzo row
      · rw [height_new old M he]
        have lb := (new_bounds hM he).1
        unfold offset at lb
        linarith only [diam,lb,(old_bounds x hxo).1,(old_bounds y hyo).2]
    · rw [height_new old M hw]
      have lb := (new_bounds hM hw).1
      unfold offset at lb
      linarith only [diam,lb,(nonneg z hz).1,(old_bounds y hyo).2]
  · rw [height_new old M hm]
    rcases hx with hxo | ⟨w,i,j,hw,rfl⟩
    · rw [height_old old M hxo]
      rcases hz with hzo | ⟨e,b,c,he,rfl⟩
      · exact False.elim (SevenRowGeometry.no_old_pair hxo hzo hm row)
      · rw [height_new old M he]
        linarith only [diam,mixed hM hxo he hm row (old_bounds x hxo).1]
    · rw [height_new old M hw]
      rcases hz with hzo | ⟨e,b,c,he,rfl⟩
      · rw [height_old old M hzo]
        linarith only [diam,mixed hM hzo hw hm (reverse_row row) (old_bounds z hzo).1]
      · rw [height_new old M he]
        exact all_new hM hw hm he row

private theorem old_region_measurable : MeasurableSet {p : Pt | P p} := by
  simp only [P,unitOpen,oldCases,Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals apply measurableSet_lt <;> fun_prop

theorem height_measurable {old : Pt → ℝ} (ho : Measurable old) (M : ℝ) :
    Measurable (height old M) := by
  classical
  have single : Measurable baseCoord := by
    unfold baseCoord
    apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
  have both : Measurable basePoint :=
    (single.comp measurable_fst).prodMk (single.comp measurable_snd)
  have high : Measurable (newHeight M) := by
    unfold newHeight tileRank SevenScoreReturns.score RefinedPerspectiveRank.rank energy n a
    fun_prop
  exact Measurable.ite old_region_measurable ho (high.comp both)

private def decode (p : Pt) (i j : ℤ) : Pt := (2*p.1-i,2*p.2-j)

private theorem decode_lift (w : Pt) (i j : ℤ) : decode (lift w i j) i j = w := by
  apply Prod.ext <;> dsimp [decode,lift] <;> ring

private theorem lift_decode (p : Pt) (i j : ℤ) : lift (decode p i j) i j = p := by
  apply Prod.ext <;> dsimp [decode,lift] <;> ring

private theorem physical_new (p : Pt) (i j : ℤ) :
    Q7 (decode p i j) i j ↔ ∃ w, Q7 w i j ∧ p = lift w i j := by
  constructor
  · exact fun h => ⟨decode p i j,h,(lift_decode p i j).symm⟩
  · rintro ⟨w,h,rfl⟩
    rwa [decode_lift]

theorem tile_measurable : MeasurableSet {p : Pt | tile p} := by
  have branch (i j : ℤ) : MeasurableSet {p : Pt | Q7 (decode p i j) i j} := by
    simp only [Q7,SevenRowGeometry.patch,SevenRowGeometry.b,unitOpen,decode,n,a,Set.ofPred_and,Set.ofPred_or]
    repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
    all_goals first | exact MeasurableSet.const _ | apply measurableSet_lt <;> fun_prop
  have iden : {p : Pt | tile p} =
      {p | P p} ∪ ({p | Q7 (decode p 1 0) 1 0} ∪
        ({p | Q7 (decode p 0 1) 0 1} ∪ {p | Q7 (decode p 0 0) 0 0})) := by
    ext p
    change (P p ∨ _) ↔ P p ∨ _ ∨ _ ∨ _
    simp only [physical_new]
    constructor
    · rintro (h | ⟨w,i,j,h,hp⟩)
      · exact Or.inl h
      · rcases h.2.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
        · exact Or.inr (Or.inl ⟨w,h,hp⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨w,h,hp⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w,h,hp⟩))
    · rintro (h | ⟨w,h,hp⟩ | ⟨w,h,hp⟩ | ⟨w,h,hp⟩)
      · exact Or.inl h
      all_goals exact Or.inr ⟨w,_,_,h,hp⟩
  rw [iden]
  exact old_region_measurable.union ((branch 1 0).union ((branch 0 1).union (branch 0 0)))

/-- Given the published old height, the physical union has a measurable bounded
height with the EHPS squared-distance gain on every modular row. -/
theorem admissible_from_old {old : Pt → ℝ} {M : ℝ} (hM : 0 ≤ M) (ho : Measurable old)
    (old_bounds : ∀ p, P p → 0 ≤ old p ∧ old p ≤ M)
    (old_gain : ∀ {x y z}, P x → P y → P z → ModRow x y z →
      chord x z ≤ old x+old z-2*old y) :
    MeasurableSet {p : Pt | tile p} ∧ ∃ (h : Pt → ℝ) (B : ℝ), Measurable h ∧
      (∀ p, tile p → 0 ≤ h p ∧ h p ≤ B) ∧
      (∀ x y z, tile x → tile y → tile z → ModRow x y z →
        chord x z ≤ h x+h z-2*h y) := by
  obtain ⟨B,hB⟩ := bounded hM old_bounds
  exact ⟨tile_measurable,height old M,B,height_measurable ho M,hB,
    fun _ _ _ => midpoint_gain hM old_bounds old_gain⟩

theorem seven_polygon_admissible :
    MeasurableSet {p : Pt | tile p} ∧ ∃ (h : Pt → ℝ) (B : ℝ), Measurable h ∧
      (∀ p, tile p → 0 ≤ h p ∧ h p ≤ B) ∧
      (∀ x y z, tile x → tile y → tile z → ModRow x y z →
        chord x z ≤ h x+h z-2*h y) :=
  admissible_from_old (by norm_num : (0:ℝ) ≤ 100000000000000)
    RefinedOldHeight.measurable_oldHeight RefinedOldHeight.old_bounds RefinedOldHeight.old_gain

#print axioms seven_polygon_admissible

end
end SevenTileHeight

