import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Integer selection of the dimension, radix and height-bin count for the
deterministic EHPS transfer. All logarithms are natural. -/
namespace RadixBoundOptimization
noncomputable section
open Real

/-- The finite count to be supplied by the tile/averaging argument. J can be
any integer above the number of bins required by the total-height range. -/
def FiniteBound (N : ℕ) (θ B r : ℝ) : Prop :=
  ∀ k M J : ℕ, 0<k → 0<M → N<M^(2*k) →
    2*(M:ℝ)^2*k*B < J → (N:ℝ)*θ^k ≤ J*r

/-- For any N>=1 the optimized bound has only a factor of order sqrt (log N)
outside exp (-2 sqrt (log(1/θ) log N)). No divisibility of N is needed. -/
theorem optimized {N : ℕ} {θ B r : ℝ} (hN : 1 ≤ N) (ht : 0<θ) (ht1 : θ<1)
    (hB : 1 ≤ B) (hr : 0 ≤ r) (bound : FiniteBound N θ B r) :
    (N:ℝ)*θ*exp (-2*sqrt ((-log θ)*log N)) /
      (12*B*(1+sqrt (log N/(-log θ)))) ≤ r := by
  let a := -log θ
  let L := log (N:ℝ)
  let s := sqrt (L/a)
  let q := a*s
  have a0 : 0<a := neg_pos.mpr (log_neg ht ht1)
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0:ℝ)<N := lt_of_lt_of_le zero_lt_one N1
  have L0 : 0 ≤ L := log_nonneg N1
  have s0 : 0 ≤ s := sqrt_nonneg _
  have q0 : 0 ≤ q := mul_nonneg a0.le s0
  have s_sq : s^2=L/a := sq_sqrt (div_nonneg L0 a0.le)
  have as2 : a*s^2=L := by rw [s_sq]; field_simp
  have idq : sqrt (a*L)=q := by
    apply (sqrt_eq_iff_eq_sq (mul_nonneg a0.le L0) q0).2
    dsimp [q]
    rw [←as2]
    ring
  let k := ⌊s⌋₊+1
  have ks : s<(k:ℝ) := by simpa [k] using Nat.lt_floor_add_one s
  have k0 : 0<k := by dsimp [k]; omega
  have kup : (k:ℝ) ≤ s+1 := by
    dsimp [k]; push_cast; linarith [Nat.floor_le s0]
  let u := exp (q/2)
  have u0 : 0<u := exp_pos _
  have u1 : 1 ≤ u := one_le_exp (by linarith)
  let M := ⌊u⌋₊+1
  have M0 : 0<M := by dsimp [M]; omega
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast M0
  have ml : u<(M:ℝ) := by simpa [M] using Nat.lt_floor_add_one u
  have mu : (M:ℝ) ≤ 2*u := by
    dsimp [M]; push_cast; linarith [Nat.floor_le u0.le]
  have Mpower : (N:ℝ)<(M:ℝ)^(2*k) := by
    calc
      (N:ℝ) = exp L := (exp_log N0).symm
      _ ≤ exp ((↑(2*k : ℕ) : ℝ)*(q/2)) := by
        apply exp_le_exp.mpr
        push_cast
        have eq : L=s*q := by dsimp [q]; nlinarith only [as2]
        rw [eq]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ks.le) q0]
      _ = u^(2*k) := exp_nat_mul (q/2) _
      _ < (M:ℝ)^(2*k) := pow_lt_pow_left₀ ml u0.le (by omega)
  have room : N < M^(2*k) := by exact_mod_cast Mpower
  have texp : θ = exp (-a) := by dsimp [a]; rw [neg_neg,exp_log ht]
  have theta_bound : θ*exp (-q) ≤ θ^k := by
    calc
      θ*exp (-q)=exp (-a-q) := by rw [texp,←exp_add]; rfl
      _ ≤ exp ((k:ℝ)*(-a)) := by
        apply exp_le_exp.mpr
        dsimp [q]
        nlinarith only [mul_nonneg (sub_nonneg.mpr kup) a0.le]
      _ = θ^k := by rw [exp_nat_mul,←texp]
  let bins := 2*(M:ℝ)^2*k*B
  let J := ⌊bins⌋₊+1
  have bins0 : 0 ≤ bins := by dsimp [bins]; positivity
  have jl : bins < (J:ℝ) := by simpa [J] using Nat.lt_floor_add_one bins
  have ju : (J:ℝ) ≤ bins+1 := by
    dsimp [J]; push_cast; linarith [Nat.floor_le bins0]
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast k0
  have work : 1 ≤ (M:ℝ)^2*k*B := by
    have a1 : (1:ℝ) ≤ (M:ℝ)^2 := one_le_pow₀ m1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 k1) hB
  have u_sq : u^2=exp q := by
    dsimp [u]; rw [sq,←exp_add]; congr 1; ring
  have mb : (M:ℝ)^2 ≤ 4*(exp q) := by
    rw [←u_sq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr mu) (show 0≤2*u+(M:ℝ) by positivity)]
  have Jbound : (J:ℝ) ≤ 12*B*(1+s)*exp q := by
    calc
      (J:ℝ) ≤ 3*((M:ℝ)^2*k*B) := by dsimp [bins] at ju; linarith only [ju,work]
      _ ≤ 3*((4*exp q)*(1+s)*B) := by gcongr; linarith
      _ = _ := by ring
  have hcount := bound k M J k0 M0 room jl
  have pre : (N:ℝ)*(θ*exp (-q)) ≤ (12*B*(1+s)*exp q)*r :=
    (mul_le_mul_of_nonneg_left theta_bound N0.le).trans
      (hcount.trans (mul_le_mul_of_nonneg_right Jbound hr))
  have cancel : exp q * exp (-q)=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have combine : exp (-2*q)=exp (-q)*exp (-q) := by rw [←exp_add]; congr 1; ring
  change (N:ℝ)*θ*exp (-2*sqrt (a*L))/(12*B*(1+s)) ≤ r
  rw [idq,combine]
  apply (div_le_iff₀ (by positivity : 0<12*B*(1+s))).2
  calc
    _ = ((N:ℝ)*(θ*exp (-q)))*exp (-q) := by ring
    _ ≤ ((12*B*(1+s)*exp q)*r)*exp (-q) := mul_le_mul_of_nonneg_right pre (exp_pos _).le
    _ = r*(12*B*(1+s)) := by
      calc
        _ = r*(12*B*(1+s))*(exp q * exp (-q)) := by ring
        _ = _ := by rw [cancel,mul_one]

/-- For each positive error the explicit factor outside the exponential is
absorbed, on a tail of the natural numbers, into the error in the leading
sqrt(log N) exponent. -/
theorem eventually_leading {θ B : ℝ} {r : ℕ → ℝ} (ht : 0<θ) (ht1 : θ<1)
    (hB : 1 ≤ B) (hr : ∀ N, 0 ≤ r N)
    (count : ∀ N, 1 ≤ N → FiniteBound N θ B (r N)) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)*exp (-(2*sqrt (-log θ)+ε)*sqrt (log N)) ≤ r N := by
  let a := -log θ
  let c := sqrt a
  let A := 12*B*(1+1/c)
  let T := max 1 (4*A/(θ*ε^2))
  have ha : 0<a := neg_pos.mpr (log_neg ht ht1)
  have hc : 0<c := sqrt_pos.mpr ha
  have hA : 0<A := by dsimp [A]; positivity
  have T1 : 1 ≤ T := le_max_left _ _
  have T0 : 0 ≤ T := by linarith
  let N₀ := ⌊exp (T^2)⌋₊+1
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hi
  have hN : 1 ≤ N := by dsimp [N₀] at hi; omega
  have Npos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have NN : (N₀:ℝ) ≤ N := by exact_mod_cast hi
  have lower : exp (T^2)<(N₀:ℝ) := by simpa [N₀] using Nat.lt_floor_add_one (exp (T^2))
  have large : T^2 ≤ log (N:ℝ) := (le_log_iff_exp_le Npos).2 (lower.le.trans NN)
  let t := sqrt (log N)
  have logs : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast hN)
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have htT : T ≤ t := by
    dsimp [t]
    rw [←sqrt_sq T0]
    exact sqrt_le_sqrt large
  have tge : 1 ≤ t := T1.trans htT
  have tlim : 4*A/(θ*ε^2) ≤ t := (le_max_right _ _).trans htT
  have bin : 12*B*(1+t/c) ≤ A*t := by
    dsimp [A]
    have aux : 1+t/c ≤ (1+1/c)*t := by
      simp only [div_eq_mul_inv]; nlinarith only [tge]
    calc
      _ ≤ (12*B)*((1+1/c)*t) := mul_le_mul_of_nonneg_left aux (by positivity)
      _ = _ := by ring
  have scale : 4*A ≤ t*(θ*ε^2) := (div_le_iff₀ (by positivity)).mp tlim
  have quad : A*t ≤ θ*((ε*t/2)^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right scale ht0]
  have step : ε*t/2 ≤ exp (ε*t/2) := by linarith only [add_one_le_exp (ε*t/2)]
  have square_bound : (ε*t/2)^2 ≤ exp (ε*t) := by
    calc
      _ ≤ (exp (ε*t/2))^2 := pow_le_pow_left₀ (by positivity) step 2
      _ = _ := by rw [sq,←exp_add]; congr 1; ring
  have denom : 12*B*(1+t/c) ≤ θ*exp (ε*t) :=
    bin.trans (quad.trans (mul_le_mul_of_nonneg_left square_bound ht.le))
  have old := optimized hN ht ht1 hB (hr N) (count N hN)
  change (N:ℝ)*θ*exp (-2*sqrt (a*log N))/(12*B*(1+sqrt (log N/a))) ≤ r N at old
  rw [sqrt_mul ha.le, sqrt_div logs] at old
  change (N:ℝ)*θ*exp (-2*(c*t))/(12*B*(1+t/c)) ≤ r N at old
  apply le_trans _ old
  apply (le_div_iff₀ (by positivity : 0<12*B*(1+t/c))).2
  change ((N:ℝ)*exp (-(2*c+ε)*t))*(12*B*(1+t/c)) ≤ _
  calc
    _ ≤ ((N:ℝ)*exp (-(2*c+ε)*t))*(θ*exp (ε*t)) :=
      mul_le_mul_of_nonneg_left denom (by positivity)
    _ = (N:ℝ)*θ*(exp (-(2*c+ε)*t)*exp (ε*t)) := by ring
    _ = _ := by rw [←exp_add]; congr 2; ring

#print axioms optimized
#print axioms eventually_leading
end
end RadixBoundOptimization
