import RidgeConvexBarrierRows

namespace RidgeConvexBarrier
open RefinedRowGeometry (Pt lift ModRow)
open HorizonRidgeParameters
noncomputable section

/-- Boundedness above suffices even for real segment parameters which are not dyadic. -/
theorem segment_max (g : ℝ → ℝ) (K : ℝ)
    (bd : ∀ u, 0≤u → u≤1 → g u≤K)
    (mid : ∀ u v, 0≤u → u≤1 → 0≤v → v≤1 → 2*g ((u+v)/2)≤g u+g v)
    {u : ℝ} (ul : 0≤u) (uh : u≤1) : g u≤max (g 0) (g 1) := by
  let S : Set ℝ := {r | ∃ t : ℝ, 0≤t ∧ t≤1 ∧ r=g t}
  have ne : S.Nonempty := ⟨g 0,0,by norm_num,by norm_num,rfl⟩
  have bounded : BddAbove S := ⟨K,by
    rintro r ⟨t,tl,th,rfl⟩
    exact bd t tl th⟩
  have up (t : ℝ) (tl : 0≤t) (th : t≤1) : g t≤sSup S :=
    le_csSup bounded ⟨t,tl,th,rfl⟩
  let M := max (g 0) (g 1)
  have ml : g 0≤M := le_max_left ..
  have mh : g 1≤M := le_max_right ..
  have half : sSup S≤(M+sSup S)/2 := by
    apply csSup_le ne
    rintro r ⟨t,tl,th,rfl⟩
    by_cases h : t≤1/2
    · have hx := mid 0 (2*t) (by norm_num) (by norm_num) (by linarith) (by linarith)
      rw [show (0+2*t)/2=t by ring] at hx
      linarith only [hx,ml,up (2*t) (by linarith) (by linarith)]
    · have hx := mid (2*t-1) 1 (by linarith) (by linarith) (by norm_num) (by norm_num)
      rw [show (2*t-1+1)/2=t by ring] at hx
      linarith only [hx,mh,up (2*t-1) (by linarith) (by linarith)]
  exact (up u ul uh).trans (by linarith only [half])

/-- The four tagged row types used in this lower bound are a subset of the
obligations of a base rank. The auxiliary shift also allows signed ranks. -/
structure RankRows (f : Data) (q K : ℝ) (J : Pt → ℝ) : Prop where
  bounded : ∀ w, f.strip w → J w≤K
  midpoint : ∀ x m z, f.strip x → f.strip m → f.strip z →
    ModRow (lift x 1 0) (lift m 1 0) (lift z 1 0) → 2*J m≤J x+J z
  mixed : ∀ p m z i j, f.P p → f.Q f.scorePatch m 1 0 → f.Q f.scorePatch z i j →
    ModRow p (lift m 1 0) (lift z i j) → q*J m≤J z

theorem rank_step {e t q K : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (th : t≤3/20) {J : Pt → ℝ}
    (rows : RankRows (frame e ep es) q K J) (hq : 1≤q) (start : 0≤J (top e t)) :
    q*J (top e t)≤J (top e (t+32*e)) := by
  let f := frame e ep es
  let s := t+32*e
  let u := theta e t
  have sl : 7/50≤s := by dsimp [s]; linarith
  have sh : s≤151/1000 := by dsimp [s]; linarith
  have strip (v : ℝ) (vl : 0≤v) (vh : v≤1) : f.strip (line e s v) :=
    strip_line ep es sl sh vl vh
  have odd {x : Pt} (h : f.strip x) : f.Q f.scorePatch x 1 0 := ⟨h,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨ul,uh,_⟩ := theta_range ep es tl th
  have ztag : f.Q f.scorePatch (line e s u) 0 0 :=
    ⟨strip u ul uh,Or.inr (Or.inr ⟨rfl,rfl,score_zero ep es tl th⟩)⟩
  have atop : f.strip (top e t) := by
    rw [← line_zero e t]
    exact strip_line ep es tl (by linarith only [th]) (by norm_num) (by norm_num)
  have nextTop : f.strip (top e s) := by rw [← line_zero]; exact strip 0 (by norm_num) (by norm_num)
  have first := rows.mixed _ _ _ 0 0 (zero_anchor_P ep es tl th) (odd atop) ztag
    (zero_anchor_row ep es tl th)
  have second := rows.mixed _ _ _ 1 0 (odd_anchor_P ep es)
    (odd (strip 1 (by norm_num) (by norm_num))) (odd nextTop) (odd_anchor_row e s)
  have mx := segment_max (fun v => J (line e s v)) K
    (fun v vl vh => rows.bounded _ (strip v vl vh))
    (fun v w vl vh wl wh => rows.midpoint _ _ _ (strip v vl vh)
      (strip _ (by linarith) (by linarith)) (strip w wl wh) (line_affine e s v w)) ul uh
  rw [line_zero] at mx
  rcases le_max_iff.mp (first.trans mx) with h|h
  · exact h
  · have nonnegB := (mul_nonneg (show 0≤q by linarith) start).trans h
    exact h.trans ((le_mul_of_one_le_left nonnegB hq).trans second)

theorem rank_iterate {e q K : ℝ} (ep : 0<e) (es : e≤1/100000000)
    {J : Pt → ℝ} (rows : RankRows (frame e ep es) q K J) (hq : 1≤q)
    (start : 0≤J (top e (7/50))) (n : ℕ) (room : (n:ℝ)*32*e≤1/100) :
    q^n*J (top e (7/50))≤J (top e (7/50+(n:ℝ)*32*e)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at room ⊢
    have nroom : (n:ℝ)*32*e≤1/100 := by linarith only [room,ep]
    have inc := ih nroom
    have sep := mul_nonneg (show 0≤(n:ℝ)*32 by positivity) ep.le
    have hq0 : 0≤q := by linarith
    have step := rank_step ep es (show 7/50≤7/50+(n:ℝ)*32*e by linarith)
      (show 7/50+(n:ℝ)*32*e≤3/20 by linarith only [nroom]) rows hq
      ((mul_nonneg (pow_nonneg hq0 n) start).trans inc)
    rw [show 7/50+((n:ℝ)+1)*32*e=(7/50+(n:ℝ)*32*e)+32*e by ring]
    apply le_trans _ step
    simpa only [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left inc hq0

#print axioms segment_max
#print axioms rank_step
#print axioms rank_iterate
end
end RidgeConvexBarrier
