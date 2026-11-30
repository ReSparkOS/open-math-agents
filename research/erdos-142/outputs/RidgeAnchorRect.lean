import RidgeConvexBarrierHeight

namespace RidgeAnchor
open RefinedRowGeometry (Pt ModRow lift)
open HorizonRidgeParameters RidgeConvexBarrier
open RefinedTileHeight (chord)
noncomputable section

abbrev InTile (f : Data) (p : Pt) := f.tile f.scorePatch p

/-- Only the two numerical inequalities in the definition of an admissible
physical height are used. No structural hypothesis on the height is imposed. -/
structure Height (f : Data) (V : Pt → ℝ) (B : ℝ) : Prop where
  upper : ∀ p, InTile f p → V p≤B
  rows : ∀ x m z, InTile f x → InTile f m → InTile f z → ModRow x m z →
    chord x z≤V x+V z-2*V m

theorem Height.weak {f V B} (c : Height f V B) : TileMidpoint f V := by
  intro x m z hx hm hz row
  have h := c.rows x m z hx hm hz row
  dsimp [chord] at h
  linarith only [h,sq_nonneg (x.1-z.1),sq_nonneg (x.2-z.2)]

theorem Height.descend {f V B} (c : Height f V B) {a b p : Pt} {v : ℝ}
    (ha : InTile f a) (hb : InTile f b) (hp : InTile f p) (row : ModRow a p b)
    (va : V a≤v) (vb : V b≤v) : V p≤v := by
  linarith only [c.weak a p b ha hp hb row,va,vb]

theorem interval_bound {g : ℝ → ℝ} {l h x B K : ℝ} (sep : l<h)
    (bd : ∀ w, l≤w → w≤h → g w≤B)
    (mid : ∀ a b, l≤a → a≤h → l≤b → b≤h → 2*g ((a+b)/2)≤g a+g b)
    (gl : g l≤K) (gh : g h≤K) (xl : l≤x) (xh : x≤h) : g x≤K := by
  let f (t : ℝ) := l+t*(h-l)
  have box {t : ℝ} (tl : 0≤t) (th : t≤1) : l≤f t ∧ f t≤h := by
    dsimp [f]
    constructor <;> nlinarith only [mul_nonneg tl (sub_nonneg.mpr sep.le),
      mul_nonneg (sub_nonneg.mpr th) (sub_nonneg.mpr sep.le)]
  have hz : f 0=l := by dsimp [f]; ring
  have ho : f 1=h := by dsimp [f]; ring
  let t := (x-l)/(h-l)
  have in0 : 0≤t := div_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr sep.le)
  have in1 : t≤1 := (div_le_one (sub_pos.mpr sep)).mpr (by linarith)
  have xt : f t=x := by dsimp [f,t]; rw [div_mul_cancel₀ _ (sub_pos.mpr sep).ne']; ring
  have hmax := segment_max (fun v => g (f v)) B
    (fun w wl wh => bd _ (box wl wh).1 (box wl wh).2)
    (fun a b al ah bl bh => by
      rw [show f ((a+b)/2)=(f a+f b)/2 by dsimp [f]; ring]
      exact mid _ _ (box al ah).1 (box al ah).2 (box bl bh).1 (box bl bh).2) in0 in1
  change g (f t)≤max (g (f 0)) (g (f 1)) at hmax
  rw [xt,hz,ho] at hmax
  exact hmax.trans (max_le gl gh)

theorem rectangle_bound {f V B} (c : Height f V B) {l h a b K : ℝ}
    (lh : l<h) (ab : a<b) (box : ∀ x y, l≤x → x≤h → a≤y → y≤b → InTile f (x,y))
    (ll : V (l,a)≤K) (lu : V (l,b)≤K) (rl : V (h,a)≤K) (ru : V (h,b)≤K)
    {x y : ℝ} (xl : l≤x) (xh : x≤h) (yl : a≤y) (yh : y≤b) : V (x,y)≤K := by
  have vert (X : ℝ) (lo : l≤X) (hi : X≤h) (bot : V (X,a)≤K) (tp : V (X,b)≤K) :
      V (X,y)≤K := by
    apply interval_bound (g:=fun t => V (X,t)) ab
      (fun w wl wh => c.upper _ (box _ _ lo hi wl wh)) _ bot tp yl yh
    intro i j il ih jl jh
    apply c.weak _ _ _ (box _ _ lo hi il ih) (box _ _ lo hi (by linarith) (by linarith))
      (box _ _ lo hi jl jh)
    exact ⟨0,0,by dsimp; push_cast; ring,by dsimp; push_cast; ring⟩
  apply interval_bound (g:=fun t => V (t,y)) lh
    (fun w wl wh => c.upper _ (box _ _ wl wh yl yh)) _
    (vert l le_rfl lh.le ll lu) (vert h lh.le le_rfl rl ru) xl xh
  intro i j il ih jl jh
  apply c.weak _ _ _ (box _ _ il ih yl yh) (box _ _ (by linarith) (by linarith) yl yh)
    (box _ _ jl jh yl yh)
  exact ⟨0,0,by dsimp; push_cast; ring,by dsimp; push_cast; ring⟩

def node (e : ℝ) (i j : ℤ) : Pt := (43/100+(i:ℝ)/16,883/1900+(j:ℝ)/16-e)

#print axioms rectangle_bound
end
end RidgeAnchor
