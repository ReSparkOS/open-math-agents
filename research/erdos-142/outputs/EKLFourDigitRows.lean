import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic

/-! Strict positive four-row gain in a one-dimensional alphabet modulo 4t+1.
The residues are represented by canonical integer digits. The modulus need
not be prime. -/

namespace EKLFourDigitRows

def digit (t x : ℤ) : Prop := (0 ≤ x ∧ x ≤ 2*t) ∨ x = 2*t+2
def height (t x : ℤ) : ℤ := x^2 + 6*t*(x%2)
def step (t d x y : ℤ) : Prop := x+d ≡ y [ZMOD 4*t+1]

private theorem step_cases {t d x y : ℤ} (ht : 3 ≤ t) (hd : 0 ≤ d)
    (hd' : d < 4*t+1) (hx : digit t x) (hy : digit t y) (hs : step t d x y) :
    y=x+d ∨ y=x+d-(4*t+1) := by
  unfold digit at hx hy
  change (x+d)%(4*t+1) = y%(4*t+1) at hs
  rw [Int.emod_eq_of_lt (show 0 ≤ y by omega) (show y < 4*t+1 by omega)] at hs
  by_cases h : x+d < 4*t+1
  · left
    rw [Int.emod_eq_of_lt (by omega) h] at hs
    exact hs.symm
  · right
    have eq : (x+d)%(4*t+1) = (x+d-(4*t+1))%(4*t+1) := by
      simp
    rw [eq,Int.emod_eq_of_lt (by omega) (by omega)] at hs
    exact hs.symm

/-- Up to reversal, every occupied row is ordinary or the displayed wrap. -/
theorem classify {t d x y z w : ℤ} (ht : 3 ≤ t) (hpos : 0 < d) (hsmall : d ≤ 2*t)
    (hx : digit t x) (hy : digit t y) (hz : digit t z) (hw : digit t w)
    (hxy : step t d x y) (hyz : step t d y z) (hzw : step t d z w) :
    (y=x+d ∧ z=x+2*d ∧ w=x+3*d) ∨
    (d=2*t-1 ∧ x=3 ∧ y=2*t+2 ∧ z=0 ∧ w=2*t-1) := by
  have h1 := step_cases ht hpos.le (by omega) hx hy hxy
  have h2 := step_cases ht hpos.le (by omega) hy hz hyz
  have h3 := step_cases ht hpos.le (by omega) hz hw hzw
  unfold digit at hx hy hz hw
  omega

theorem ordinary_gain (t x d : ℤ) :
    height t x + height t (x+3*d) - height t (x+d) - height t (x+2*d) = 4*d^2 := by
  have parity : x%2 + (x+3*d)%2 = (x+d)%2 + (x+2*d)%2 := by omega
  unfold height
  linear_combination (6*t)*parity

theorem exceptional_gain (t : ℤ) :
    height t 3 + height t (2*t-1) - height t (2*t+2) - height t 0 = 6 := by
  have h1 : (2*t-1)%2=1 := by omega
  have h0 : (2*t+2)%2=0 := by omega
  simp [height,h1,h0]
  ring

private theorem small_gain {t d x y z w : ℤ} (ht : 3 ≤ t) (hd : 0 < d) (hs : d ≤ 2*t)
    (hx : digit t x) (hy : digit t y) (hz : digit t z) (hw : digit t w)
    (hxy : step t d x y) (hyz : step t d y z) (hzw : step t d z w) :
    4 ≤ height t x + height t w - height t y - height t z := by
  rcases classify ht hd hs hx hy hz hw hxy hyz hzw with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rw [ordinary_gain]
    nlinarith [sq_nonneg (d-1)]
  · rw [exceptional_gain]
    norm_num

private theorem reverse_step {t d x y : ℤ} (h : step t d x y) :
    step t (4*t+1-d) y x := by
  unfold step at *
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨-z-1,by linear_combination -hz⟩

theorem gain {t d x y z w : ℤ} (ht : 3 ≤ t) (hpos : 0 < d) (hmod : d < 4*t+1)
    (hx : digit t x) (hy : digit t y) (hz : digit t z) (hw : digit t w)
    (hxy : step t d x y) (hyz : step t d y z) (hzw : step t d z w) :
    4 ≤ height t x + height t w - height t y - height t z := by
  by_cases hs : d ≤ 2*t
  · exact small_gain ht hpos hs hx hy hz hw hxy hyz hzw
  · have h := small_gain ht (d:=4*t+1-d) (by omega) (by omega) hw hz hy hx
      (reverse_step hzw) (reverse_step hyz) (reverse_step hxy)
    linarith only [h]

private theorem coord_gain {m : ℕ} [NeZero m] {t : ℤ} (ht : 3 ≤ t)
    (hm : (m:ℤ)=4*t+1) {d x y z w : ZMod m}
    (hx : digit t x.val) (hy : digit t y.val) (hz : digit t z.val) (hw : digit t w.val)
    (hxy : x+d=y) (hyz : y+d=z) (hzw : z+d=w) (hn : d ≠ 0) :
    4 ≤ height t x.val + height t w.val - height t y.val - height t z.val := by
  have hs {a b : ZMod m} (h : a+d=b) : step t d.val a.val b.val := by
    unfold step
    rw [← hm]
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
    simpa using h
  have hd : 0 < d.val := Nat.pos_of_ne_zero (fun eq => hn (by
    rw [← ZMod.natCast_zmod_val d,eq]; simp))
  have hm' : (d.val:ℤ)<m := by exact_mod_cast d.val_lt
  exact gain ht (by exact_mod_cast hd) (hm ▸ hm') hx hy hz hw (hs hxy) (hs hyz) (hs hzw)

def wordHeight {I : Type*} [Fintype I] {m : ℕ} (t : ℤ) (x : I → ZMod m) : ℤ :=
  ∑ i, height t (x i).val

/-- Every fixed total-height level in the digit alphabet has no progression
with a nonzero vector step, for any finite product of Z/(4t+1). -/
theorem common_level_free {I : Type*} [Fintype I] {m : ℕ} [NeZero m] {t : ℤ}
    (ht : 3 ≤ t) (hm : (m:ℤ)=4*t+1) {x y z w d : I → ZMod m}
    (hx : ∀ i, digit t (x i).val) (hy : ∀ i, digit t (y i).val)
    (hz : ∀ i, digit t (z i).val) (hw : ∀ i, digit t (w i).val)
    (hxy : x+d=y) (hyz : y+d=z) (hzw : z+d=w)
    (h1 : wordHeight t x = wordHeight t y) (h2 : wordHeight t z = wordHeight t w) :
    d=0 := by
  classical
  let g (i : I) : ℤ := height t (x i).val + height t (w i).val -
    height t (y i).val - height t (z i).val
  have strict (i : I) (hi : d i≠0) : 4 ≤ g i :=
    coord_gain ht hm (hx i) (hy i) (hz i) (hw i)
      (congrFun hxy i) (congrFun hyz i) (congrFun hzw i) hi
  have nonneg (i : I) : 0 ≤ g i := by
    by_cases h : d i=0
    · have q1 : x i=y i := by simpa [h] using congrFun hxy i
      have q2 : z i=w i := by simpa [h] using congrFun hzw i
      simp [g,q1,q2]
    · linarith only [strict i h]
  have total : ∑ i, g i = 0 := by
    simp only [g,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    change wordHeight t x+wordHeight t w-wordHeight t y-wordHeight t z=0
    omega
  funext i
  by_contra hn
  have hi : d i≠0 := hn
  have le := Finset.single_le_sum (f:=g) (fun j _ => nonneg j) (Finset.mem_univ i)
  linarith only [le,total,strict i hi]

#print axioms classify
#print axioms ordinary_gain
#print axioms exceptional_gain
#print axioms gain
#print axioms common_level_free

end EKLFourDigitRows
