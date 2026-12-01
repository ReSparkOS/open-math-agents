import Mathlib.Tactic

namespace SeamFiniteRange
variable {ι : Type*}

/-- A tight row provides a step toward a zero, through either endpoint. -/
inductive ReachesZero (R : ι → ι → ι → ℝ → Prop) (v : ι → ℝ) : ι → Prop where
  | zero (i) : v i=0 → ReachesZero R v i
  | left {m a b c} : R m a b c → 2*v m=v a+v b+c →
      ReachesZero R v a → ReachesZero R v m
  | right {m a b c} : R m a b c → 2*v m=v a+v b+c →
      ReachesZero R v b → ReachesZero R v m

/-- The checker's reachability witnesses certify the least nonnegative feasible vector.
The costs may vanish. -/
theorem least [Fintype ι] {R : ι → ι → ι → ℝ → Prop} {v w : ι → ℝ}
    (wpos : ∀ i, 0 ≤ w i) (feas : ∀ m a b c, R m a b c → w a+w b+c ≤ 2*w m)
    (reach : ∀ m, ReachesZero R v m) (i : ι) : v i≤w i := by
  classical
  obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ (fun k => v k-w k)
    (Finset.univ_nonempty_iff.mpr ⟨i⟩)
  have descent {m} (path : ReachesZero R v m) :
      (∀ k, v k-w k≤v m-w m) → v m≤w m := by
    induction path with
    | zero x hz => intro _; rw [hz]; exact wpos x
    | @left m a b c row tight _ ih =>
      intro h
      have eq : v a-w a=v m-w m := by linarith only [h a,h b,feas m a b c row,tight]
      have low := ih (fun k => (h k).trans eq.ge)
      linarith only [low,eq]
    | @right m a b c row tight _ ih =>
      intro h
      have eq : v b-w b=v m-w m := by linarith only [h a,h b,feas m a b c row,tight]
      have low := ih (fun k => (h k).trans eq.ge)
      linarith only [low,eq]
  have hmax (k) := best k (Finset.mem_univ k)
  have hj := descent (reach j) hmax
  have hi := hmax i
  linarith only [hj,hi]

#print axioms least
end SeamFiniteRange
