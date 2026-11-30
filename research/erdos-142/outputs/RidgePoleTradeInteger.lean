import RidgePoleTradeFinite

namespace RidgePoleTrade
noncomputable section

private theorem small_count (n : ℕ) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- A finite, integral form of the square-root-logarithm estimate. -/
theorem effective_integer (N d : ℕ) (large : 180000≤d) (room : N≤2^((d+1)^2)) :
    (N:ℝ)≤(2:ℝ)^(1333*d/500)*(rothNumberNat N:ℝ) := by
  let u := d+1
  let j := (3*u+51)/52
  let b := (2*u+2)/3+1
  let k := 13*j
  let M := 2^b
  let J := 2^(2*b+969)*k
  have uk : 3*u≤4*k := by dsimp [k,j]; omega
  have ub : 2*u<3*b := by dsimp [b]; omega
  have up : 0<u := by dsimp [u]; omega
  have kp : 0<k := by omega
  have mp : 0<M := by dsimp [M]; positivity
  have sq : u^2<b*(2*k) := by
    have a := Nat.mul_lt_mul_of_pos_left ub (show 0<3*u by omega)
    have h := Nat.mul_le_mul_right (3*b) uk
    nlinarith only [a,h]
  have fits : N<M^(2*k) := by
    dsimp only [M]; rw [←pow_mul]
    exact room.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) sq)
  have jug : 2*(M:ℝ)^2*k*(2:ℝ)^967 < (J:ℝ) := by
    dsimp [J,M]; push_cast
    rw [pow_add (2:ℝ) (2*b) 969,show 2*b=b*2 by omega,pow_mul (2:ℝ) b 2,
      show (2:ℝ)^969=4*2^967 by rw [show 969=2+967 by decide,pow_add (2:ℝ) 2 967]; ring]
    have pos : 0<((2:ℝ)^b)^2*(k:ℝ)*(2:ℝ)^967 := by positivity
    nlinarith only [pos]
  have finite := finite_certificate N k M J kp mp fits jug
  have density : 1≤theta^13*(2:ℝ)^23 := by norm_num [theta]
  have dd := one_le_pow₀ density (n:=j)
  rw [mul_pow,←pow_mul,←pow_mul] at dd
  change 1≤theta^k*(2:ℝ)^(23*j) at dd
  have small : k≤2^(15+u/32768) := by
    rw [pow_add]
    have kj : k≤u := by dsimp [k,j,u]; omega
    have v : u≤32768*(u/32768+1) := by omega
    exact kj.trans (v.trans (Nat.mul_le_mul_left 32768 (small_count _)))
  have expbound : 23*j+(2*b+969)+(15+u/32768)≤1333*d/500 := by
    dsimp [j,b,u]; omega
  have castJ : (J:ℝ)=(2:ℝ)^(2*b+969)*k := by dsimp only [J]; push_cast; rfl
  have jle : (2:ℝ)^(23*j)*(J:ℝ)≤(2:ℝ)^(1333*d/500) := by
    rw [castJ,←mul_assoc,←pow_add]
    have asc : (k:ℝ)≤(2:ℝ)^(15+u/32768) := by exact_mod_cast small
    calc
      _ ≤ (2:ℝ)^(23*j+(2*b+969))*2^(15+u/32768) :=
        mul_le_mul_of_nonneg_left asc (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) expbound
  calc
    (N:ℝ)≤(N:ℝ)*(theta^k*2^(23*j)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left dd (Nat.cast_nonneg N)
    _ = ((N:ℝ)*theta^k)*2^(23*j) := by ring
    _ ≤ ((J:ℝ)*(rothNumberNat N:ℝ))*2^(23*j) :=
      mul_le_mul_of_nonneg_right finite (by positivity)
    _ = ((2:ℝ)^(23*j)*J)*(rothNumberNat N:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right jle (Nat.cast_nonneg _)

#print axioms effective_integer
end
end RidgePoleTrade
