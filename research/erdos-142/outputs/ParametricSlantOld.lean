import RefinedOldHeight

/-! The old-region EHPS argument for variable cuts and possibly nonlinear
paired walls. Local control is needed only on the range B < s < c. -/
namespace ParametricSlantOld
open RefinedRowGeometry (Pt unitOpen ModRow)
open RefinedTileHeight (chord)
open RefinedOldHeight (level shift folded)
open private int_carry from RefinedOldHeight

noncomputable section

structure Frame where
  A : ℝ
  B : ℝ
  c : ℝ
  tau : ℝ → ℝ
  modulus : ℝ
  modulusPos : 0<modulus
  half : B = A + 1/2
  noCarry : 2*c-1 ≤ A+B
  wallNonneg : ∀ s, B<s → s<c → 0≤tau s
  wallCap : ∀ s, B<s → s<c → s+tau s≤5/4
  wallSteps : ∀ s t, B<s → s≤t → t<c →
      -(modulus*(t-s))≤(t+tau t)-(s+tau s) ∧ (t+tau t)-(s+tau s)≤modulus*(t-s)

def oldCases (F : Frame) (e : ℝ) (p : Pt) : Prop :=
  (1/2<p.1 ∧ F.A<p.1+p.2 ∧ p.1+p.2<F.B) ∨
  (1/2<p.1 ∧ p.2<1/2-F.tau (p.1+p.2) ∧ F.B+e<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ F.B+e<p.1+p.2 ∧
      3/2+F.modulus*e-F.tau (p.1+p.2)<2*p.1+p.2)

def P (F : Frame) (e : ℝ) (p : Pt) : Prop :=
  unitOpen p ∧ p.1+p.2<F.c ∧ oldCases F e p

variable {F : Frame}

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
    (he : 0≤e) (px : P F e x) (pz : P F e z) (hy : 0<y.1 ∧ y.1<1)
    (hx : ¬x.1<1/2) (hz : z.1<1/2) (close : |level x-level z|<e)
    (row : x.1+z.1=2*y.1+k) :
    folded x^2+folded z^2-2*folded y^2-(x.1-z.1)^2/2=z.1-1/4 ∧ 1/4<z.1 := by
  obtain ⟨hu,slant⟩ : F.B+e<z.1+z.2 ∧ 3/2+F.modulus*e-F.tau (z.1+z.2)<2*z.1+z.2 := by
    rcases pz.2.2 with h|h|h
    · linarith [h.1]
    · linarith [h.1]
    · exact ⟨h.2.2.1,h.2.2.2⟩
  have sc := (abs_lt.mp close).1
  unfold level at sc
  have small : x.2<1/2-F.tau (x.1+x.2) := by
    rcases px.2.2 with h|h|h
    · linarith [h.2.2]
    · exact h.2.1
    · exact (hx h.1).elim
  have close' := (abs_lt.mp close).2
  unfold level at close'
  have bx : F.B<x.1+x.2 := by linarith only [sc,hu]
  have bz : F.B<z.1+z.2 := by linarith only [hu,he]
  have difference : (z.1+z.2+F.tau (z.1+z.2)) -
      (x.1+x.2+F.tau (x.1+x.2))<F.modulus*e := by
    by_cases ord : x.1+x.2≤z.1+z.2
    · have h := (F.wallSteps _ _ bx ord pz.2.1).2
      nlinarith only [h,mul_pos F.modulusPos (show 0<e-((z.1+z.2)-(x.1+x.2)) by linarith only [sc])]
    · have h := (F.wallSteps _ _ bz (not_le.mp ord).le px.2.1).1
      nlinarith only [h,mul_pos F.modulusPos (show 0<e-((x.1+x.2)-(z.1+z.2)) by linarith only [close'])]
  have sum : ¬x.1+z.1<1 := by linarith only [difference,slant,small]
  have fm := fold_mid px.1 hy pz.1 row
  rw [if_neg sum] at fm
  constructor
  · rw [fm]
    simp only [folded,shift,if_neg hx,if_pos hz,sub_zero]
    ring
  · linarith only [F.wallCap _ bz pz.2.1,slant,mul_nonneg F.modulusPos.le he]

/-- The middle can be any point with first coordinate in (0,1).
No hypothesis on its level or its second coordinate is needed. -/
theorem folded_gain {e : ℝ} {x y z : Pt} {k : ℤ}
    (he : 0≤e) (px : P F e x) (pz : P F e z) (hy : 0<y.1 ∧ y.1<1)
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

private theorem bottom {e : ℝ} {p : Pt} (he : 0≤e) (hp : P F e p) :
    F.A<p.1+p.2 := by
  rcases hp.2.2 with h|h|h
  · exact h.2.1
  · linarith [h.2.2,F.half]
  · linarith [h.2.2.1,F.half]

private theorem lower_right {e : ℝ} {p : Pt} (he : 0≤e) (hp : P F e p)
    (low : p.1+p.2<F.B) : 1/2<p.1 := by
  rcases hp.2.2 with h|h|h
  · exact h.1
  · exact h.1
  · linarith [h.2.2.1]

theorem level_gain {e : ℝ} {x y z : Pt} (he : 0≤e)
    (px : P F e x) (py : P F e y) (pz : P F e z) (row : ModRow x y z) :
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
  have upper : F.B<y.1+y.2 := by linarith [F.half]
  have xx := lower_right he px (by linarith [py.2.1,F.noCarry])
  have zx := lower_right he pz (by linarith [py.2.1,F.noCarry])
  rcases py.2.2 with hm|hm|hm
  · linarith [hm.2.2]
  · have ht := F.wallNonneg _ upper py.2.1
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

private theorem fold_bounds {e : ℝ} {p : Pt} (h : P F e p) : 0 ≤ folded p ∧ folded p ≤ 1/2 := by
  obtain ⟨⟨lo,hi,_,_⟩,_,_⟩ := h
  unfold folded shift
  split <;> constructor <;> linarith

private theorem level_nonneg {e : ℝ} {p : Pt} (h : P F e p) : 0 ≤ level p := by
  unfold level; linarith [h.1.1,h.1.2.2.1]

theorem old_bounds {e : ℝ} (p : Pt) (h : P F e p) :
    0 ≤ oldHeight e p ∧ oldHeight e p ≤ M e := by
  have l := level_nonneg h
  have u : level p ≤ 2 := by unfold level; linarith [h.1.2.1,h.1.2.2.2]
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
theorem old_gain {e : ℝ} (ep : 0 < e) (eu : e < 1/48) {x y z : Pt} (px : P F e x) (py : P F e y) (pz : P F e z) (r : ModRow x y z) :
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

/-- A larger separator preserves all bounds. It can be chosen independently
of the active Lipschitz constant; in particular K=2 admits a 4ε separator. -/
def widen (F : Frame) (K : ℝ) (le : F.modulus≤K) : Frame :=
  { F with modulus := K, modulusPos := lt_of_lt_of_le F.modulusPos le
           wallSteps := by
             intro s t lo st hi
             obtain ⟨lower,upper⟩ := F.wallSteps s t lo st hi
             have enlarged := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr st)
             exact ⟨by linarith only [lower,enlarged], upper.trans enlarged⟩ }

theorem widen_subset (F : Frame) {K e : ℝ} (le : F.modulus≤K) (ep : 0≤e) {p : Pt}
    (hp : P (widen F K le) e p) : P F e p := by
  refine ⟨hp.1,hp.2.1,?_⟩
  rcases hp.2.2 with old | right | ⟨left,high,gap,slant⟩
  · exact Or.inl old
  · exact Or.inr (Or.inl right)
  · refine Or.inr (Or.inr ⟨left,high,gap,?_⟩)
    change 3/2+K*e-F.tau (p.1+p.2)<2*p.1+p.2 at slant
    linarith only [slant,mul_le_mul_of_nonneg_right le ep]

/-- The minimum of two paired walls with the same modulus has that modulus.
This allows polygonal walls to be assembled from finitely many affine ones. -/
def minFrame (F G : Frame) (sB : G.B=F.B) (sc : G.c=F.c)
    (sMod : G.modulus=F.modulus) : Frame where
  A := F.A
  B := F.B
  c := F.c
  tau := fun t => min (F.tau t) (G.tau t)
  modulus := F.modulus
  modulusPos := F.modulusPos
  half := F.half
  noCarry := F.noCarry
  wallNonneg := by
    intro t lo hi
    exact le_min (F.wallNonneg _ lo hi) (G.wallNonneg _ (sB ▸ lo) (sc ▸ hi))
  wallCap := by
    intro t lo hi
    have h := F.wallCap _ lo hi
    linarith only [h, min_le_left (F.tau t) (G.tau t)]
  wallSteps := by
    intro s t lo st hi
    have ⟨lf,uf⟩ := F.wallSteps _ _ lo st hi
    have ⟨lg,ug⟩ := G.wallSteps _ _ (sB ▸ lo) st (sc ▸ hi)
    rw [sMod] at lg ug
    by_cases l : F.tau s≤G.tau s <;> by_cases r : F.tau t≤G.tau t
    all_goals simp only [min_def, l, r, if_true, if_false]; constructor <;> linarith

/-- Exact wall data for the positively trimmed rational example, independent of e. -/
def exampleFrame : Frame where
  A := 25/42
  B := 23/21
  c := 31/26
  tau := fun s => (1/98)*(23/42+2*(33/29)*(31/26-s))
  modulus := 1
  modulusPos := by norm_num
  half := by norm_num
  noCarry := by norm_num
  wallNonneg := by intro s _ hc; linarith
  wallCap := by intro s _ hc; linarith
  wallSteps := by intro s t _ st _; constructor <;> linarith

theorem example_old_gain {e : ℝ} (ep : 0<e) (eu : e<1/48) {x y z : Pt}
    (px : P exampleFrame e x) (py : P exampleFrame e y) (pz : P exampleFrame e z)
    (r : ModRow x y z) : chord x z ≤ oldHeight e x + oldHeight e z - 2*oldHeight e y :=
  old_gain ep eu px py pz r

#print axioms minFrame
#print axioms widen_subset
#print axioms example_old_gain
#print axioms old_gain
#print axioms old_bounds
#print axioms measurable_oldHeight
end
end ParametricSlantOld

