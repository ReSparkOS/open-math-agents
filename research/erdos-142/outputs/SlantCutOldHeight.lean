import SlantCutOld
import RefinedOldHeight

/-! Geometric proofs for the shifted old polygons. The folded estimate
requires only the first-coordinate midpoint congruence. -/
namespace SlantCutOldHeight
open RefinedRowGeometry (Pt unitOpen ModRow)
open SlantCutOld (P)
open RefinedTileHeight (chord)
open RefinedOldHeight (level shift folded)
open private int_carry from RefinedOldHeight

noncomputable section

def oldHeight (e : ℝ) (p : Pt) : ℝ := (24/e^2)*(level p)^2 + 6*(folded p)^2
def M (e : ℝ) : ℝ := 96/e^2 + 2

private theorem fold_mid {x y z : Pt} {k : ℤ}
    (hx : unitOpen x) (hy : 0<y.1 ∧ y.1<1) (hz : unitOpen z)
    (row : x.1+z.1=2*y.1+k) :
    folded y = if x.1+z.1<1 then (x.1+z.1)/2 else (x.1+z.1-1)/2 := by
  rcases int_carry ⟨hx.1,hx.2.1⟩ hy ⟨hz.1,hz.2.1⟩ row with rfl | rfl | rfl <;>
    norm_num at row <;> unfold folded shift <;> split <;> split <;>
    linarith [hx.1,hx.2.1,hz.1,hz.2.1,hy.1,hy.2]

private theorem opposite {e : ℝ} {x y z : Pt} {k : ℤ}
    (_he : 0≤e) (px : P e x) (pz : P e z) (hy : 0<y.1 ∧ y.1<1)
    (hx : ¬x.1<1/2) (hz : z.1<1/2) (close : |level x-level z|<e)
    (row : x.1+z.1=2*y.1+k) :
    folded x^2+folded z^2-2*folded y^2-(x.1-z.1)^2/2=z.1-1/4 ∧ 1/4<z.1 := by
  obtain ⟨hu,slant⟩ : 123/112+e<z.1+z.2 ∧ 3/2+e-SlantCutOld.tau (z.1+z.2)<2*z.1+z.2 := by
    rcases pz.2.2 with h|h|h
    · linarith [h.1]
    · linarith [h.1]
    · exact ⟨h.2.2.1,h.2.2.2⟩
  have sc := (abs_lt.mp close).1
  unfold level at sc
  have small : x.2<1/2-SlantCutOld.tau (x.1+x.2) := by
    rcases px.2.2 with h|h|h
    · linarith [h.2.2]
    · exact h.2.1
    · exact (hx h.1).elim
  unfold SlantCutOld.tau at small slant
  have close' := (abs_lt.mp close).2
  unfold level at close'
  have sum : ¬x.1+z.1<1 := by linarith
  have fm := fold_mid px.1 hy pz.1 row
  rw [if_neg sum] at fm
  constructor
  · rw [fm]
    simp only [folded,shift,if_neg hx,if_pos hz,sub_zero]
    ring
  · linarith [pz.2.1]

/-- The middle can be any point with first coordinate in (0,1).
No hypothesis on its level or its second coordinate is needed. -/
theorem folded_gain {e : ℝ} {x y z : Pt} {k : ℤ}
    (he : 0≤e) (px : P e x) (pz : P e z) (hy : 0<y.1 ∧ y.1<1)
    (close : |level x-level z|<e) (row : x.1+z.1=2*y.1+k) :
    (x.1-z.1)^2/2 ≤ folded x^2+folded z^2-2*folded y^2 := by
  have fm := fold_mid px.1 hy pz.1 row
  by_cases hx : x.1<1/2 <;> by_cases hz : z.1<1/2
  · rw [if_pos (show x.1+z.1<1 by linarith)] at fm
    rw [fm]
    simp only [folded,shift,if_pos hx,if_pos hz,sub_zero]
    nlinarith
  · have sw : |level z-level x|<e := by rwa [abs_sub_comm]
    obtain ⟨h,v⟩ := opposite he pz px hy hz hx sw (by linarith : z.1+x.1=2*y.1+k)
    nlinarith
  · obtain ⟨h,v⟩ := opposite he px pz hy hx hz close row
    linarith
  · rw [if_neg (show ¬x.1+z.1<1 by linarith)] at fm
    rw [fm]
    simp only [folded,shift,if_neg hx,if_neg hz]
    nlinarith

private theorem bottom {e : ℝ} {p : Pt} (he : 0≤e) (hp : P e p) :
    67/112<p.1+p.2 := by
  rcases hp.2.2 with h|h|h
  · exact h.2.1
  · linarith [h.2.2]
  · linarith [h.2.2.1]

private theorem lower_right {e : ℝ} {p : Pt} (he : 0≤e) (hp : P e p)
    (low : p.1+p.2<123/112) : 1/2<p.1 := by
  rcases hp.2.2 with h|h|h
  · exact h.1
  · exact h.1
  · linarith [h.2.2.1]

theorem level_gain {e : ℝ} {x y z : Pt} (he : 0≤e)
    (px : P e x) (py : P e y) (pz : P e z) (row : ModRow x y z) :
    2*level y≤level x+level z := by
  rcases row with ⟨k,j,rx,ry⟩
  by_contra! bad
  unfold level at bad
  have negR : ((k+j : ℤ):ℝ)<0 := by push_cast; linarith
  have negZ : k+j<0 := by exact_mod_cast negR
  have stepZ : k+j≤ -1 := by omega
  have step : (k:ℝ)+(j:ℝ)≤ -1 := by exact_mod_cast stepZ
  have sx := bottom he px
  have sz := bottom he pz
  have upper : 123/112<y.1+y.2 := by linarith
  have xx := lower_right he px (by linarith [py.2.1])
  have zx := lower_right he pz (by linarith [py.2.1])
  rcases py.2.2 with hm|hm|hm
  · linarith [hm.2.2]
  · have ht : 0<SlantCutOld.tau (y.1+y.2) := by unfold SlantCutOld.tau; linarith [py.2.1]
    have kp : (-1:ℝ)<k := by linarith [py.1.2.1]
    have jp : (-1:ℝ)<j := by linarith [hm.2.1,px.1.2.2.1,pz.1.2.2.1]
    have k0 : (-1:ℤ)<k := by exact_mod_cast kp
    have j0 : (-1:ℤ)<j := by exact_mod_cast jp
    omega
  · have kp : (0:ℝ)<k := by linarith [hm.1]
    have jp : (-2:ℝ)<j := by linarith [py.1.2.2.2,px.1.2.2.1,pz.1.2.2.1]
    have k0 : (0:ℤ)<k := by exact_mod_cast kp
    have j0 : (-2:ℤ)<j := by exact_mod_cast jp
    omega

private theorem fold_bounds {e : ℝ} {p : Pt} (h : P e p) : 0 ≤ folded p ∧ folded p ≤ 1/2 := by
  obtain ⟨⟨lo,hi,_,_⟩,_,_⟩ := h
  unfold folded shift
  split <;> constructor <;> linarith

private theorem level_nonneg {e : ℝ} {p : Pt} (h : P e p) : 0 ≤ level p := by
  unfold level; linarith [h.1.1,h.1.2.2.1]

theorem old_bounds {e : ℝ} (p : Pt) (h : P e p) :
    0 ≤ oldHeight e p ∧ oldHeight e p ≤ M e := by
  have l := level_nonneg h
  have u : level p ≤ 2 := by unfold level; linarith [h.2.1]
  have ⟨s,t⟩ := fold_bounds h
  have l2 : (level p)^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 2+level p by linarith)]
  have f2 : (folded p)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ 1/2+folded p by linarith)]
  have hp := mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ 24/e^2 by positivity)
  unfold oldHeight M
  constructor
  · positivity
  · rw [show (96:ℝ)/e^2=(24/e^2)*4 by ring]
    linarith

/-- The published old height pays the ordinary squared chord on every physical
integer-carry midpoint row of the retained EHPS polygons. -/
theorem old_gain {e : ℝ} (ep : 0 < e) (eu : e < 1/48) {x y z : Pt} (px : P e x) (py : P e y) (pz : P e z) (r : ModRow x y z) :
    chord x z ≤ oldHeight e x+oldHeight e z-2*oldHeight e y := by
  have avg := level_gain ep.le px py pz r
  obtain ⟨k,j,rx,ry⟩ := r
  have e1 : e<1 := by linarith
  have e2 : e^2 ≤ 1 := by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr e1.le)]
  have lev : level x-level z = (x.1-z.1)+(x.2-z.2) := by unfold level; ring
  have ns := level_nonneg py
  have mean : level y ≤ (level x+level z)/2 := by linarith
  have lx := (px.1)
  have lz := (pz.1)
  obtain ⟨xl,xu,xbl,xbu⟩ := lx
  obtain ⟨zl,zu,zbl,zbu⟩ := lz
  have diam : (x.1-z.1)^2+(x.2-z.2)^2 ≤ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-(x.1-z.1) by linarith) (show 0 ≤ 1+(x.1-z.1) by linarith),
      mul_nonneg (show 0 ≤ 1-(x.2-z.2) by linarith) (show 0 ≤ 1+(x.2-z.2) by linarith)]
  obtain ⟨fl,fu⟩ := fold_bounds py
  have gy : (folded y)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr fu) (show 0 ≤ 1/2+folded y by linarith)]
  have main := AnisotropicMidpoint.primary_gain _ _ _ ns mean
  have casesEHPS : e^2/2 ≤ (level x)^2+(level z)^2-2*(level y)^2 ∨
      (x.1-z.1)^2/2 ≤ (folded x)^2+(folded z)^2-2*(folded y)^2 := by
    by_cases close : |level x-level z| < e
    · exact Or.inr (folded_gain ep.le px pz ⟨py.1.1, py.1.2.1⟩ close rx)
    · left
      have sep := le_of_not_gt close
      have sq : e^2 ≤ (level x-level z)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ ep.le sep 2
      linarith only [sq, main]
  have paid := AnisotropicMidpoint.ehps_row e (level x) (level y) (level z)
    (x.1-z.1) (x.2-z.2) ((folded x)^2) ((folded y)^2) ((folded z)^2)
    ep e1 lev ns mean diam (sq_nonneg _) (sq_nonneg _) gy casesEHPS
  have extra : 0 ≤ (6/e^2)*((x.1-z.1)+(x.2-z.2))^2 := by positivity
  unfold AnisotropicMidpoint.height at paid
  unfold chord oldHeight
  linarith only [paid,extra]

theorem measurable_oldHeight (e : ℝ) : Measurable (oldHeight e) := by
  have hs : Measurable shift := by
    apply Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const
  have hf : Measurable folded := measurable_fst.sub hs
  have hl : Measurable level := measurable_fst.add measurable_snd
  unfold oldHeight
  exact (measurable_const.mul (hl.pow_const 2)).add (measurable_const.mul (hf.pow_const 2))

#print axioms old_gain
#print axioms old_bounds
#print axioms measurable_oldHeight
end
end SlantCutOldHeight

