import BufferedPoleUnion

namespace SeamPoleEnvelope

/-- Every admissible choice of pole and activation budget lies above the
balanced curve. The conclusion is cleared of its positive denominator. -/
theorem necessary {X Y b p u r : ℝ} (left : 1/2≤X) (right : X≤1)
    (interval : X≤2*b-1) (pole : p<1/2) (ratio : 1≤r)
    (budget : r*(b-p-u*(1/2-p))≤2*(1/2-p))
    (guard : r*(2*b-1-X)*(X-p)≤Y*((1+X)/2-p))
    (active : u*(X-p)≤Y) :
    (2*b-1-X)*(3*X-1)≤2*X*Y := by
  let h := 1/2-p
  let A := X-1/2
  let B := b-1/2
  have hp : 0<h := sub_pos.mpr pole
  have A0 : 0≤A := sub_nonneg.mpr left
  have B0 : 0≤B := by dsimp [B]; linarith only [interval,left]
  have Xp : 0<X := by linarith only [left]
  have dx : 0<X-p := by linarith only [left,pole]
  have L0 : 0≤2*b-1-X := by linarith only [interval]
  rcases le_total (X/2) h with hi|lo
  · have smaller := mul_nonneg (sub_nonneg.mpr ratio) (mul_nonneg L0 dx.le)
    have old : (2*b-1-X)*(X-p)≤Y*((1+X)/2-p) := by nlinarith only [smaller,guard]
    have comp := BufferedPoleUnion.guard_nested
      (show p≤(1-X)/2 by dsimp [h] at hi; linarith only [hi]) right
      (show 0<(1+X)/2-(1-X)/2 by linarith only [Xp])
    have dp : 0<(1+X)/2-p := by linarith only [left,pole]
    have val : (2*b-1-X)*((X-p)/((1+X)/2-p))≤Y := by
      rw [←mul_div_assoc,div_le_iff₀ dp]; exact old
    have res := (mul_le_mul_of_nonneg_left comp L0).trans val
    rw [show (1+X)/2-(1-X)/2=X by ring,←mul_div_assoc,div_le_iff₀ Xp] at res
    nlinarith only [res]
  · have raw : b-p-u*h≤2*h := by
      by_contra! bad
      have positive : 0≤b-p-u*h := by linarith only [bad,hp]
      have t := mul_nonneg (sub_nonneg.mpr ratio) positive
      change r*(b-p-u*h)≤2*h at budget
      nlinarith only [bad,t,budget]
    have lower : B-h≤u*h := by dsimp [B,h] at *; linarith only [raw]
    have act : (A+h)*u≤Y := by dsimp [A,h]; nlinarith only [active]
    have z := mul_le_mul_of_nonneg_left lower (add_nonneg A0 hp.le)
    have t := mul_le_mul_of_nonneg_right act hp.le
    have floor : (A+h)*(B-h)≤Y*h := by nlinarith only [z,t]
    have one := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg A0 B0)
    have two := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg hp.le Xp.le)
    have g := mul_le_mul_of_nonneg_right floor Xp.le
    apply (mul_le_mul_iff_left₀ hp).mp
    dsimp [A,B] at g one
    nlinarith only [g,one,two]

#print axioms necessary
end SeamPoleEnvelope
