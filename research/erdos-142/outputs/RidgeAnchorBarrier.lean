import RidgeAnchorGap

namespace RidgeAnchor
open RefinedRowGeometry (Pt ModRow lift)
open HorizonRidgeParameters RidgeConvexBarrier
noncomputable section

def excess (V : Pt → ℝ) (e : ℝ) (w : Pt) := V (lift w 1 0) - (V (node e 8 0)-1/8)

theorem excess_start (V : Pt → ℝ) (e : ℝ) : excess V e (top e (7/50))=1/8 := by
  have h : lift (top e (7/50)) 1 0=node e 8 0 := by
    apply Prod.ext <;> dsimp [node,lift,top,site] <;> push_cast <;> ring
  rw [excess,h]
  ring

theorem excess_step {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (th : t≤3/20) {V B} (c : Height (frame e ep es) V B)
    (pos : 0≤excess V e (top e t)) :
    2*excess V e (top e t)≤excess V e (top e (t+32*e)) := by
  let f := frame e ep es
  let s := t+32*e
  let u := theta e t
  let M := V (node e 8 0)-1/8
  have odd {w : Pt} (h : f.strip w) : f.Q f.scorePatch w 1 0 := ⟨h,Or.inl ⟨rfl,rfl⟩⟩
  have tagged {w : Pt} {i j : ℤ} (z : f.Q f.scorePatch w i j) : InTile f (lift w i j) :=
    Or.inr ⟨_,_,_,z,rfl⟩
  have mixed {p w z : Pt} {i j : ℤ} (hp : f.P p) (hm : f.strip w)
      (hz : f.Q f.scorePatch z i j) (row : ModRow p (lift w 1 0) (lift z i j)) (old : V p≤M) :
      2*excess V e w≤excess V e z := by
    have h := c.weak _ _ _ (Or.inl hp) (tagged (odd hm)) (tagged hz) row
    rw [lift_tie c.weak hz (odd hz.1)] at h
    change 2*(V (lift w 1 0)-M)≤V (lift z 1 0)-M
    linarith only [h,old]
  have sl : 7/50≤s := by dsimp [s]; linarith only [tl,ep]
  have sh : s≤151/1000 := by dsimp [s]; linarith only [th,es]
  have strip (v : ℝ) (vl : 0≤v) (vh : v≤1) : f.strip (line e s v) :=
    strip_line ep es sl sh vl vh
  have atop : f.strip (top e t) := by
    rw [← line_zero]; exact strip_line ep es tl (by linarith only [th]) (by norm_num) (by norm_num)
  have nextTop : f.strip (top e s) := by rw [← line_zero]; exact strip 0 (by norm_num) (by norm_num)
  obtain ⟨ul,uh,_⟩ := theta_range ep es tl th
  have ztag : f.Q f.scorePatch (line e s u) 0 0 :=
    ⟨strip u ul uh,Or.inr (Or.inr ⟨rfl,rfl,score_zero ep es tl th⟩)⟩
  obtain ⟨gap0,gap1⟩ := anchor_gap ep es tl th c
  have first := mixed (zero_anchor_P ep es tl th) atop ztag (zero_anchor_row ep es tl th) gap0
  have second := mixed (odd_anchor_P ep es) (strip 1 (by norm_num) (by norm_num))
    (odd nextTop) (odd_anchor_row e s) gap1
  have mx := segment_max (fun v => excess V e (line e s v)) (B-M)
    (fun v vl vh => sub_le_sub_right (c.upper _ (tagged (odd (strip v vl vh)))) M)
    (fun v w vl vh wl wh => by
      have h := c.weak _ _ _ (tagged (odd (strip v vl vh)))
        (tagged (odd (strip _ (by linarith) (by linarith)))) (tagged (odd (strip w wl wh)))
        (line_affine e s v w)
      dsimp [excess]; linarith only [h]) ul uh
  rw [line_zero] at mx
  rcases le_max_iff.mp (first.trans mx) with h|h
  · exact h
  · linarith only [h,pos,second]

/-- Every bounded squared-distance height has an exponential oscillation on the
canonical score patch. The height may be redefined jointly on all regions. -/
theorem unrestricted_growth {e : ℝ} (ep : 0<e) (es : e≤1/100000000)
    {V B} (c : Height (frame e ep es) V B) (n : ℕ) (room : (n:ℝ)*32*e≤1/100) :
    ((2:ℝ)^n-1)/8 ≤ V (lift (top e (7/50+(n:ℝ)*32*e)) 1 0)-V (node e 8 0) := by
  have climb (k : ℕ) (kr : (k:ℝ)*32*e≤1/100) :
      (2:ℝ)^k/8 ≤ excess V e (top e (7/50+(k:ℝ)*32*e)) := by
    induction k with
    | zero => simp [excess_start]
    | succ k ih =>
      push_cast at kr ⊢
      have room' : (k:ℝ)*32*e≤1/100 := by linarith only [kr,ep]
      have prev := ih room'
      have slope := mul_nonneg (show 0≤(k:ℝ)*32 by positivity) ep.le
      have step := excess_step ep es (show 7/50≤7/50+(k:ℝ)*32*e by linarith only [slope])
        (show 7/50+(k:ℝ)*32*e≤3/20 by linarith only [room']) c
        ((show 0≤(2:ℝ)^k/8 by positivity).trans prev)
      rw [show 7/50+((k:ℝ)+1)*32*e=(7/50+(k:ℝ)*32*e)+32*e by ring,pow_succ]
      linarith only [step,prev]
  have h := climb n room
  dsimp [excess] at h
  linarith only [h]

theorem unrestricted_cap {e : ℝ} (ep : 0<e) (es : e≤1/100000000)
    {V B} (c : Height (frame e ep es) V B)
    (lo : 0≤V (node e 8 0)) (n : ℕ) (room : (n:ℝ)*32*e≤1/100) :
    ((2:ℝ)^n-1)/8 ≤ B := by
  have grow := unrestricted_growth ep es c n room
  have st : (frame e ep es).strip (top e (7/50+(n:ℝ)*32*e)) := by
    rw [← line_zero]
    apply strip_line ep es _ _ (by norm_num) (by norm_num)
    · have pos := mul_nonneg (show 0≤(n:ℝ)*32 by positivity) ep.le
      linarith only [pos]
    · linarith only [room]
  have cap := c.upper _ (Or.inr ⟨_,1,0,⟨st,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩)
  linarith only [grow,cap,lo]

#print axioms unrestricted_growth
#print axioms unrestricted_cap

/-- In the usual admissibility convention all values are nonnegative. The
proved gap above an old anchor then also gives a lower bound on the start. -/
theorem admissible_cap {e : ℝ} (ep : 0<e) (es : e≤1/100000000)
    {V B} (c : Height (frame e ep es) V B)
    (nonneg : ∀ p, InTile (frame e ep es) p → 0≤V p)
    (n : ℕ) (room : (n:ℝ)*32*e≤1/100) : (2:ℝ)^n/8 ≤ B := by
  have gap := (anchor_gap ep es (t:=7/50) le_rfl (by norm_num) c).2
  have oldpos := nonneg _ (Or.inl (odd_anchor_P ep es))
  have shifted : Height (frame e ep es) (fun p => V p-1/8) (B-1/8) := by
    refine ⟨fun p hp => sub_le_sub_right (c.upper p hp) _,?_⟩
    intro x m z hx hm hz row
    linarith only [c.rows x m z hx hm hz row]
  have h := unrestricted_cap ep es shifted (by linarith only [gap,oldpos]) n room
  linarith only [h]

theorem fixed_admissible_cap {V B}
    (c : Height (frame (1/1000000000000) (by norm_num) (by norm_num)) V B)
    (nonneg : ∀ p, InTile (frame (1/1000000000000) (by norm_num) (by norm_num)) p → 0≤V p) :
    (2:ℝ)^312500000/8 ≤ B :=
  admissible_cap (by norm_num) (by norm_num) c nonneg 312500000 (by norm_num)

#print axioms admissible_cap
#print axioms fixed_admissible_cap
end
end RidgeAnchor
