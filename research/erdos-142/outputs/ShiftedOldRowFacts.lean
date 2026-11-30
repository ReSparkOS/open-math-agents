import ShiftedCutOld
import RefinedOldHeight

/-! Geometric proofs for the shifted old polygons. The folded estimate
requires only the first-coordinate midpoint congruence. -/
namespace ShiftedOldRowFacts
open RefinedRowGeometry (Pt unitOpen ModRow)
open ShiftedCutOld (P)
open RefinedOldHeight (level shift folded)
open private int_carry from RefinedOldHeight

private theorem fold_mid {x y z : Pt} {k : ℤ}
    (hx : unitOpen x) (hy : 0<y.1 ∧ y.1<1) (hz : unitOpen z)
    (row : x.1+z.1=2*y.1+k) :
    folded y = if x.1+z.1<1 then (x.1+z.1)/2 else (x.1+z.1-1)/2 := by
  rcases int_carry ⟨hx.1,hx.2.1⟩ hy ⟨hz.1,hz.2.1⟩ row with rfl | rfl | rfl <;>
    norm_num at row <;> unfold folded shift <;> split <;> split <;>
    linarith [hx.1,hx.2.1,hz.1,hz.2.1,hy.1,hy.2]

private theorem opposite {e : ℝ} {x y z : Pt} {k : ℤ}
    (he : 0≤e) (px : P e x) (pz : P e z) (hy : 0<y.1 ∧ y.1<1)
    (hx : ¬x.1<1/2) (hz : z.1<1/2) (close : |level x-level z|<e)
    (row : x.1+z.1=2*y.1+k) :
    folded x^2+folded z^2-2*folded y^2-(x.1-z.1)^2/2=z.1-1/4 ∧ 1/4<z.1 := by
  obtain ⟨hu,slant⟩ : 221/192+e<z.1+z.2 ∧ 3/2+e<2*z.1+z.2 := by
    rcases pz.2.2 with h|h|h
    · linarith [h.1]
    · linarith [h.1]
    · exact ⟨h.2.2.1,h.2.2.2⟩
  have sc := (abs_lt.mp close).1
  unfold level at sc
  have small : x.2<1/2 := by
    rcases px.2.2 with h|h|h
    · linarith [h.2.2]
    · exact h.2.1
    · exact (hx h.1).elim
  have sum : ¬x.1+z.1<1 := by linarith
  have fm := fold_mid px.1 hy pz.1 row
  rw [if_neg sum] at fm
  constructor
  · rw [fm]
    simp only [folded,shift,if_neg hx,if_pos hz,sub_zero]
    ring
  · linarith [pz.1.2.2.2]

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
    125/192<p.1+p.2 := by
  rcases hp.2.2 with h|h|h
  · exact h.2.1
  · linarith [h.2.2]
  · linarith [h.2.2.1]

private theorem lower_right {e : ℝ} {p : Pt} (he : 0≤e) (hp : P e p)
    (low : p.1+p.2<221/192) : 1/2<p.1 := by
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
  have upper : 221/192<y.1+y.2 := by linarith
  have xx := lower_right he px (by linarith [py.2.1])
  have zx := lower_right he pz (by linarith [py.2.1])
  rcases py.2.2 with hm|hm|hm
  · linarith [hm.2.2]
  · have kp : (-1:ℝ)<k := by linarith [py.1.2.1]
    have jp : (-1:ℝ)<j := by linarith [hm.2.1,px.1.2.2.1,pz.1.2.2.1]
    have k0 : (-1:ℤ)<k := by exact_mod_cast kp
    have j0 : (-1:ℤ)<j := by exact_mod_cast jp
    omega
  · have kp : (0:ℝ)<k := by linarith [hm.1]
    have jp : (-2:ℝ)<j := by linarith [py.1.2.2.2,px.1.2.2.1,pz.1.2.2.1]
    have k0 : (0:ℤ)<k := by exact_mod_cast kp
    have j0 : (-2:ℤ)<j := by exact_mod_cast jp
    omega

#print axioms folded_gain
#print axioms level_gain
end ShiftedOldRowFacts
