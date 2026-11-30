import PlanarTileIntegerBound

/-! Extending a planar height across a separated patch with a doubling level. -/
namespace TopPatchTransfer

open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (chord energy)
open private reverse_row sq_one base_coord_lift from RefinedTileHeight
noncomputable section

/-- All positions here are physical. On the new patch, base decodes the two
sheet coordinates and v is the positive level. The all-new field records just
the ordinary midpoint and same-tag chord consequences. -/
structure Geometry (K P : Pt → Prop) (η : ℝ) where
  base : Pt → Pt
  v : Pt → ℝ
  measurable_base : Measurable base
  measurable_v : Measurable v
  measurable_old : MeasurableSet {p | K p}
  measurable_patch : MeasurableSet {p | P p}
  disjoint : ∀ p, P p → ¬ K p
  old_unit : ∀ p, K p → unitOpen p
  patch_unit : ∀ p, P p → unitOpen p
  base_unit : ∀ p, P p → unitOpen (base p)
  level_bounds : ∀ p, P p → η ≤ v p ∧ v p ≤ 1
  positive : 0 < η
  old_old : ∀ x y z, K x → P y → K z → ModRow x y z → False
  mixed : ∀ x y z, K x → P y → P z → ModRow x y z → 2 * v y ≤ v z
  all_new : ∀ x y z, P x → P y → P z → ModRow x y z →
    (base x).1 + (base z).1 = 2 * (base y).1 ∧
    (base x).2 + (base z).2 = 2 * (base y).2 ∧
    v x + v z = 2 * v y ∧ chord x z = chord (base x) (base z) / 4

theorem same_tag_chord (x z : Pt) (i j : ℤ) :
    chord (lift x i j) (lift z i j) = chord x z / 4 := by
  unfold chord lift
  ring

theorem measurable_basePoint : Measurable RefinedTileHeight.basePoint := by
  have m : Measurable RefinedTileHeight.baseCoord := by
    unfold RefinedTileHeight.baseCoord
    apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
  exact (m.comp measurable_fst).prodMk (m.comp measurable_snd)

theorem basePoint_lift {w : Pt} {i j : ℤ} (hw : unitOpen w)
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) :
    RefinedTileHeight.basePoint (lift w i j) = w :=
  Prod.ext (base_coord_lift w.1 i ⟨hw.1,hw.2.1⟩ hi)
    (base_coord_lift w.2 j hw.2.2 hj)

private theorem unit_energy {p : Pt} (hp : unitOpen p) : 0 ≤ energy p ∧ energy p ≤ 1 := by
  unfold energy
  refine ⟨by positivity, ?_⟩
  linarith only [sq_one (show -1 ≤ p.1 by linarith [hp.1]) hp.2.1.le,
    sq_one (show -1 ≤ p.2 by linarith [hp.2.2.1]) hp.2.2.2.le]

private theorem unit_chord {p q : Pt} (hp : unitOpen p) (hq : unitOpen q) : chord p q ≤ 2 := by
  unfold chord
  linarith only [sq_one (show -1 ≤ p.1-q.1 by linarith [hp.1,hq.2.1])
    (show p.1-q.1 ≤ 1 by linarith [hp.2.1,hq.1]),
    sq_one (show -1 ≤ p.2-q.2 by linarith [hp.2.2.1,hq.2.2.2])
    (show p.2-q.2 ≤ 1 by linarith [hp.2.2.2,hq.2.2.1])]

variable {K P : Pt → Prop} {η B : ℝ} {old : Pt → ℝ}

def offset (B : ℝ) : ℝ := 2 * max 0 B + 2
def scale (B η : ℝ) : ℝ := (offset B + 4) / η^2

def newHeight (g : Geometry K P η) (B : ℝ) (p : Pt) : ℝ :=
  offset B + scale B η * (g.v p)^2 + energy (g.base p)

def height (g : Geometry K P η) (old : Pt → ℝ) (B : ℝ) (p : Pt) : ℝ := by
  classical exact if K p then old p else newHeight g B p

def cap (B η : ℝ) : ℝ := max B (offset B + scale B η + 1)

/-- The extension has an explicit measurable height and finite cap. -/
theorem admissible (g : Geometry K P η) (old_meas : Measurable old)
    (old_bound : ∀ p, K p → 0 ≤ old p ∧ old p ≤ B)
    (old_gain : ∀ x y z, K x → K y → K z → ModRow x y z →
      chord x z ≤ old x + old z - 2 * old y) :
    MeasurableSet {p | K p ∨ P p} ∧ Measurable (height g old B) ∧
    (∀ p, K p ∨ P p → 0 ≤ height g old B p ∧ height g old B p ≤ cap B η) ∧
    (∀ x y z, K x ∨ P x → K y ∨ P y → K z ∨ P z → ModRow x y z →
      chord x z ≤ height g old B x + height g old B z - 2 * height g old B y) := by
  classical
  have off0 : 0 ≤ offset B := by unfold offset; linarith only [le_max_left 0 B]
  have sc0 : 0 ≤ scale B η := by unfold scale; positivity
  have paid : scale B η * η^2 = offset B + 4 := by
    unfold scale
    exact div_mul_cancel₀ _ (pow_ne_zero _ g.positive.ne')
  have old_eq {p : Pt} (h : K p) : height g old B p = old p := by simp [height,h]
  have new_eq {p : Pt} (h : P p) : height g old B p = newHeight g B p := by
    simp [height,g.disjoint p h]
  have nb {p : Pt} (h : P p) :
      offset B ≤ newHeight g B p ∧ newHeight g B p ≤ offset B + scale B η + 1 := by
    obtain ⟨lo,hi⟩ := g.level_bounds p h
    have sqv := sq_one (show -1 ≤ g.v p by linarith only [g.positive,lo]) hi
    obtain ⟨eu,eb⟩ := unit_energy (g.base_unit p h)
    unfold newHeight
    constructor
    · linarith only [mul_nonneg sc0 (sq_nonneg (g.v p)),eu]
    · linarith only [mul_le_mul_of_nonneg_left sqv sc0,eb]
  have bounds (p : Pt) (hp : K p ∨ P p) :
      0 ≤ height g old B p ∧ height g old B p ≤ cap B η := by
    rcases hp with h | h
    · rw [old_eq h]
      exact ⟨(old_bound p h).1,(old_bound p h).2.trans (le_max_left _ _)⟩
    · rw [new_eq h]
      exact ⟨off0.trans (nb h).1,(nb h).2.trans (le_max_right _ _)⟩
  have mix {x y z : Pt} (hx : K x) (hy : P y) (hz : P z) (r : ModRow x y z) :
      2 ≤ newHeight g B z - 2 * newHeight g B y := by
    have m := g.mixed x y z hx hy hz r
    have ym := (g.level_bounds y hy).1
    have yp := g.positive.le.trans ym
    have step : η^2 ≤ (g.v z)^2 - 2 * (g.v y)^2 := by
      have s₁ := pow_le_pow_left₀ (by linarith only [yp] : 0 ≤ 2*g.v y) m 2
      have s₂ := pow_le_pow_left₀ g.positive.le ym 2
      nlinarith only [s₁,s₂,sq_nonneg (g.v y)]
    have earn := mul_le_mul_of_nonneg_left step sc0
    rw [paid] at earn
    unfold newHeight
    nlinarith only [earn,(unit_energy (g.base_unit z hz)).1,(unit_energy (g.base_unit y hy)).2]
  have alln {x y z : Pt} (hx : P x) (hy : P y) (hz : P z) (r : ModRow x y z) :
      chord x z ≤ newHeight g B x + newHeight g B z - 2 * newHeight g B y := by
    obtain ⟨rx,ry,rv,rc⟩ := g.all_new x y z hx hy hz r
    have en : energy (g.base x) + energy (g.base z) - 2 * energy (g.base y) = chord x z := by
      rw [rc]
      unfold energy chord
      rw [show (g.base y).1=((g.base x).1+(g.base z).1)/2 by linarith only [rx],
          show (g.base y).2=((g.base x).2+(g.base z).2)/2 by linarith only [ry]]
      ring
    have vc : 2 * (g.v y)^2 ≤ (g.v x)^2 + (g.v z)^2 := by
      rw [show g.v y=(g.v x+g.v z)/2 by linarith only [rv]]
      nlinarith only [sq_nonneg (g.v x-g.v z)]
    unfold newHeight
    nlinarith only [en,mul_le_mul_of_nonneg_left vc sc0]
  have meas : Measurable (newHeight g B) := by
    have hv := g.measurable_v
    have hb := g.measurable_base
    unfold newHeight energy
    fun_prop
  refine ⟨g.measurable_old.union g.measurable_patch,
    Measurable.ite g.measurable_old old_meas meas,bounds,?_⟩
  intro x y z hx hy hz r
  have uu (p : Pt) (h : K p ∨ P p) := h.elim (g.old_unit p) (g.patch_unit p)
  have diam := unit_chord (uu x hx) (uu z hz)
  rcases hy with yo | yn
  · rw [old_eq yo]
    have ym := (old_bound y yo).2.trans (le_max_right 0 B)
    rcases hx with xo | xn
    · rw [old_eq xo]
      rcases hz with zo | zn
      · rw [old_eq zo]
        exact old_gain x y z xo yo zo r
      · rw [new_eq zn]
        have lo := (nb zn).1
        unfold offset at lo
        linarith only [diam,lo,ym,(old_bound x xo).1]
    · rw [new_eq xn]
      have lo := (nb xn).1
      unfold offset at lo
      linarith only [diam,lo,ym,(bounds z hz).1]
  · rw [new_eq yn]
    rcases hx with xo | xn <;> rcases hz with zo | zn
    · exact (g.old_old x y z xo yn zo r).elim
    · rw [old_eq xo,new_eq zn]
      linarith only [diam,mix xo yn zn r,(old_bound x xo).1]
    · rw [new_eq xn,old_eq zo]
      linarith only [diam,mix zo yn xn (reverse_row r),(old_bound z zo).1]
    · rw [new_eq xn,new_eq zn]
      exact alln xn yn zn r

theorem transfer (g : Geometry K P η) (old_meas : Measurable old)
    (old_bound : ∀ p, K p → 0 ≤ old p ∧ old p ≤ B)
    (old_gain : ∀ x y z, K x → K y → K z → ModRow x y z →
      chord x z ≤ old x + old z - 2 * old y)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (mass : θ ≤ MeasureTheory.volume.real {p | K p ∨ P p}) (err : ℝ) (herr : 0 < err) :
    ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient θ+err)*
      Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨hm,hh,hb,hg⟩ := admissible g old_meas old_bound old_gain
  exact PlanarTileIntegerBound.eventual_lower_bound hm
    (fun p h => h.elim (g.old_unit p) (g.patch_unit p)) hh hb hg hθ hθ' mass err herr

#print axioms admissible
#print axioms transfer
end
end TopPatchTransfer
