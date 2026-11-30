import Mathlib.Tactic

/-! The two simultaneous integral relations in the anchored small model. -/
namespace RoundedMidpointAnchor
noncomputable section

def code (s w : ℝ) (x : ℤ) : ℤ := ⌊(1+s)*(x:ℝ)+w⌋
def err (s w : ℝ) (x : ℤ) : ℝ := (1+s)*(x:ℝ)+w-code s w x
def Good (s w : ℝ) (x : ℤ) : Prop := err s w x < 1/8

def residue (x z y v : ℤ) := x+z-y-v

private theorem err_nonneg (s w : ℝ) (x : ℤ) : 0 ≤ err s w x := by
  exact sub_nonneg.mpr (Int.floor_le _)

private theorem round_error {s w : ℝ} {x z y v : ℤ}
    (hx : Good s w x) (hz : Good s w z) (hy : Good s w y) (hv : Good s w v) :
    let r := residue x z y v;
    let u := residue (code s w x) (code s w z) (code s w y) (code s w v);
    -(1/4:ℝ) < (1+s)*(r:ℝ)-(u:ℝ) ∧ (1+s)*(r:ℝ)-(u:ℝ)<1/4 := by
  have id : (1+s)*((residue x z y v:ℤ):ℝ)-
        ((residue (code s w x) (code s w z) (code s w y) (code s w v):ℤ):ℝ)
      = err s w x+err s w z-err s w y-err s w v := by
    simp only [residue,Int.cast_add,Int.cast_sub,err]
    ring
  dsimp only
  rw [id]
  unfold Good at hx hz hy hv
  constructor <;> linarith only [hx,hz,hy,hv,err_nonneg s w x,err_nonneg s w z,
    err_nonneg s w y,err_nonneg s w v]

/-- A triple is obtained by taking v=y. The result applies to all four-site
relations of target 0 or target 1, with the same fixed code. -/
theorem preserves_and_reflects {s w : ℝ} {p j x z y v : ℤ}
    (sl : 0≤s) (sh : s≤1/64) (target : j=0 ∨ j=1)
    (hx : Good s w x) (hz : Good s w z) (hy : Good s w y) (hv : Good s w v)
    (separated : residue x z y v ≠ j → ∀ k : ℤ,
      (1/2:ℝ) < abs ((1+s)*((residue x z y v:ℤ):ℝ)-(1+s)*(j:ℝ)-(p:ℝ)*(k:ℝ))) :
    (∃ k : ℤ, residue (code s w x) (code s w z) (code s w y) (code s w v)=j+p*k) ↔
      residue x z y v=j := by
  obtain ⟨lo,hi⟩ := round_error hx hz hy hv
  have bound : 0≤s*(j:ℝ) ∧ s*(j:ℝ)≤1/64 := by
    rcases target with rfl|rfl <;> norm_num
    exact ⟨sl,sh⟩
  constructor
  · rintro ⟨k,hk⟩
    by_contra hr
    have bad := separated hr k
    have eq := congrArg (fun i : ℤ => (i:ℝ)) hk
    push_cast at eq
    rcases lt_abs.mp bad with h|h <;> linarith only [lo,hi,h,eq,bound.1,bound.2]
  · intro hr
    refine ⟨0,?_⟩
    rw [hr] at lo hi
    let u := residue (code s w x) (code s w z) (code s w y) (code s w v)
    change -(1/4:ℝ)<(1+s)*(j:ℝ)-(u:ℝ) at lo
    change (1+s)*(j:ℝ)-(u:ℝ)<1/4 at hi
    have lb : ((j-1:ℤ):ℝ)<(u:ℝ) := by push_cast; linarith only [hi,bound.1]
    have ub : (u:ℝ)<((j+1:ℤ):ℝ) := by push_cast; linarith only [lo,bound.2]
    have L : j-1<u := by exact_mod_cast lb
    have U : u<j+1 := by exact_mod_cast ub
    change u=j+p*0
    omega

#print axioms preserves_and_reflects
end
end RoundedMidpointAnchor
