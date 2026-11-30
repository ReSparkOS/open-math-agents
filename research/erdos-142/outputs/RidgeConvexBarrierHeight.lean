import RidgeConvexBarrier

namespace RidgeConvexBarrier
open RefinedRowGeometry (Pt lift ModRow)
open HorizonRidgeParameters
noncomputable section

def TileMidpoint (f : Data) (V : Pt → ℝ) : Prop :=
  ∀ x m z, f.tile f.scorePatch x → f.tile f.scorePatch m → f.tile f.scorePatch z →
    ModRow x m z → 2*V m≤V x+V z

theorem lift_tie {f : Data} {V : Pt → ℝ} (mid : TileMidpoint f V) {w : Pt}
    {i j k l : ℤ} (a : f.Q f.scorePatch w i j) (b : f.Q f.scorePatch w k l) :
    V (lift w i j)=V (lift w k l) := by
  have modr (i j k l : ℤ) : ModRow (lift w i j) (lift w k l) (lift w i j) := by
    refine ⟨i-k,j-l,?_,?_⟩ <;> dsimp [lift] <;> push_cast <;> ring
  have ha : f.tile f.scorePatch (lift w i j) := Or.inr ⟨_,_,_,a,rfl⟩
  have hb : f.tile f.scorePatch (lift w k l) := Or.inr ⟨_,_,_,b,rfl⟩
  linarith only [mid _ _ _ ha hb ha (modr i j k l),mid _ _ _ hb ha hb (modr k l i j)]

theorem shifted_rows {f : Data} {V : Pt → ℝ} {oldCap cap : ℝ} (mid : TileMidpoint f V)
    (upper : ∀ p, f.tile f.scorePatch p → V p≤cap)
    (old : ∀ p, f.P p → V p≤oldCap) :
    RankRows f 2 (cap-oldCap) (fun w => V (lift w 1 0)-oldCap) := by
  have odd {w : Pt} (h : f.strip w) : f.Q f.scorePatch w 1 0 := ⟨h,Or.inl ⟨rfl,rfl⟩⟩
  have tagged {w : Pt} {i j : ℤ} (h : f.Q f.scorePatch w i j) :
      f.tile f.scorePatch (lift w i j) := Or.inr ⟨_,_,_,h,rfl⟩
  constructor
  · intro w hw
    exact sub_le_sub_right (upper _ (tagged (odd hw))) oldCap
  · intro x m z hx hm hz row
    linarith only [mid _ _ _ (tagged (odd hx)) (tagged (odd hm)) (tagged (odd hz)) row]
  · intro p m z i j hp hm hz row
    have h := mid _ _ _ (Or.inl hp) (tagged hm) (tagged hz) row
    rw [lift_tie mid hz (odd hz.1)] at h
    linarith only [h,old p hp]

/-- A height on the whole score patch which puts the starting new lift above
every old anchor pays exponentially in the reciprocal trim. -/
theorem height_cap {e cap oldCap : ℝ} (ep : 0<e) (es : e≤1/100000000)
    {V : Pt → ℝ} (mid : TileMidpoint (frame e ep es) V)
    (upper : ∀ p, (frame e ep es).tile (frame e ep es).scorePatch p → V p≤cap)
    (old : ∀ p, (frame e ep es).P p → V p≤oldCap)
    (start : oldCap≤V (lift (top e (7/50)) 1 0)) (n : ℕ)
    (room : (n:ℝ)*32*e≤1/100) :
    (2:ℝ)^n*(V (lift (top e (7/50)) 1 0)-oldCap)≤cap-oldCap := by
  have rows := shifted_rows mid upper old
  have it := rank_iterate ep es rows (by norm_num) (sub_nonneg.mpr start) n room
  have hstrip : (frame e ep es).strip (top e (7/50+(n:ℝ)*32*e)) := by
    rw [← line_zero]
    apply strip_line ep es _ _ (by norm_num) (by norm_num)
    · have h := mul_nonneg (show 0≤(n:ℝ)*32 by positivity) ep.le
      linarith only [h]
    · linarith only [room]
  exact it.trans (rows.bounded _ hstrip)

theorem fixed_rank {J : Pt → ℝ} {K : ℝ}
    (rows : RankRows (frame (1/1000000000000) (by norm_num) (by norm_num)) (5/2) K J)
    (start : 0≤J (top (1/1000000000000) (7/50))) :
    (5/2:ℝ)^312500000*J (top (1/1000000000000) (7/50))≤K := by
  let e : ℝ := 1/1000000000000
  have ep : 0<e := by norm_num [e]
  have es : e≤1/100000000 := by norm_num [e]
  have h := rank_iterate ep es rows (by norm_num) start 312500000 (by norm_num [e])
  apply h.trans
  apply rows.bounded
  rw [← line_zero]
  apply strip_line ep es <;> norm_num [e]

#print axioms lift_tie
#print axioms height_cap
#print axioms fixed_rank
end
end RidgeConvexBarrier
