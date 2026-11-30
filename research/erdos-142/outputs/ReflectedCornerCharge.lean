import CriticalCutRank

/-! The fixed old partner that obstructs reopening the cut a > 1/2. -/
namespace ReflectedCornerCharge

theorem partner {L a n t : ℝ} :
    let b := L-a-n
    let ae := 2*a-1-t
    let ne := 2*n+t
    let be := L-ae-ne
    (1-a+ae/2 = 1/2-t/2) ∧ (1/2-b+be/2 = 1-L/2) ∧
    ((1/2-t/2)+(1-L/2) = (3-L)/2-t/2) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- The affine change from a middle's (a,n) to an endpoint's (a,n)
    multiplies each component difference by two. -/
theorem doubles_differences (a n a' n' t : ℝ) :
    ((2*a-1-t)-(2*a'-1-t), (2*n+t)-(2*n'+t)) =
    (2*(a-a'),2*(n-n')) := by
  apply Prod.ext <;> dsimp <;> ring

theorem root_loss {C a n : ℝ} (c : C<1) (p : 0<n) (h : a<C) :
    2*n/(C-(2*a-1)) < n/(C-a) := by
  have positive : 0<C-(2*a-1) := by linarith
  apply (div_lt_div_iff₀ positive (sub_pos.mpr h)).2
  nlinarith only [mul_pos p (sub_pos.mpr c)]

#print axioms partner
#print axioms doubles_differences
#print axioms root_loss
end ReflectedCornerCharge
