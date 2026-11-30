import CubicSiftWeightedInputAudit
import CubicSiftUniformRoundingAudit
import CubicSiftLocalAudit
import CubicSiftRoundingScaleAudit
import CubicSiftTailAudit

/-! From the clipped weight to density, progression, and difference estimates
for a single finite set sampled simultaneously at every shift. -/
namespace CubicSiftRoundedInputAudit
noncomputable section
open scoped BigOperators Classical
open CubicSiftProductMomentAudit

variable {G : Type*} [Fintype G] [AddCommGroup G]

def avg (f : G → ℝ) : ℝ := (∑ x, f x)/(Fintype.card G : ℝ)
def triple (f : G → ℝ) : ℝ := (∑ x, ∑ t, f (x-t)*f x*f (x+t))/(Fintype.card G : ℝ)^2
def prob (s T : ℝ) (f : G → ℝ) (x : G) := s*min (f x) T

private theorem avg_mono {f g : G → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

omit [AddCommGroup G] in
private theorem avg_scale (c : ℝ) (f : G → ℝ) : avg (fun x => c*f x) = c*avg f := by
  simp only [avg, ← Finset.mul_sum]; ring

omit [AddCommGroup G] in
private theorem avg_sub (f h : G → ℝ) : avg (fun x => f x - h x) = avg f-avg h := by
  simp [avg,Finset.sum_sub_distrib, sub_div]

theorem clipped_average {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) (F : G → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hmean : avg F = 1) :
    s*(1-avg (fun x => (F x)^2)/T) ≤ avg (prob s T F) ∧ avg (prob s T F) ≤ s := by
  have clip (x : G) : F x - T⁻¹*(F x)^2 ≤ min (F x) T := by
    apply le_min
    · exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr hT.le) (sq_nonneg _))
    · apply (mul_le_mul_iff_right₀ hT).mp
      field_simp
      nlinarith [sq_nonneg (F x-T),mul_nonneg (hF x) hT.le]
  have lower := avg_mono clip
  rw [avg_sub,avg_scale,hmean] at lower
  have upper : avg (fun x => min (F x) T) ≤ 1 := (avg_mono (fun x => min_le_left (F x) T)).trans_eq hmean
  unfold prob
  rw [avg_scale]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hs
    simpa only [div_eq_inv_mul] using lower
  · simpa using mul_le_mul_of_nonneg_left upper hs

omit [Fintype G] [AddCommGroup G] in
private theorem prob_bounds {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    (F : G → ℝ) (hF : ∀ x, 0 ≤ F x) (x : G) :
    0 ≤ prob s T F x ∧ prob s T F x ≤ s*F x :=
  ⟨mul_nonneg hs (le_min (hF x) hT), mul_le_mul_of_nonneg_left (min_le_left _ _) hs⟩

theorem pair_expectation {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (F : G → ℝ)
    (hF : ∀ x, 0 ≤ F x) (t : G) (ht : t ≠ 0) :
    CubicSiftSamplingMeanAudit.expect (prob s T F) (CubicSiftSamplingMeanAudit.diffCount t) ≤
    s^2*avg (fun x => F x*F (x+t)) := by
  rw [CubicSiftSamplingMeanAudit.mean_diff _ _ ht, ← avg_scale]
  apply avg_mono
  intro x
  have H := mul_le_mul (prob_bounds hs hT F hF x).2 (prob_bounds hs hT F hF (x+t)).2
    (prob_bounds hs hT F hF _).1 (mul_nonneg hs (hF _))
  linarith only [H]

theorem progression_expectation {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) (F : G → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hmean : avg F = 1) (dbl : Function.Injective (fun t : G => t+t)) :
    CubicSiftSamplingMeanAudit.expect (prob s T F) CubicSiftSamplingMeanAudit.apCount ≤
      s^3*triple F + s/Fintype.card G := by
  let θ := prob s T F
  have bound (x t : G) : θ (x-t)*θ x*θ (x+t) ≤ s^3*(F (x-t)*F x*F (x+t)) := by
    have b := prob_bounds hs hT.le F hF
    have h := mul_le_mul
      (mul_le_mul (b (x-t)).2 (b x).2 (b _).1 (mul_nonneg hs (hF _)))
      (b (x+t)).2 (b _).1 (mul_nonneg (mul_nonneg hs (hF _)) (mul_nonneg hs (hF _)))
    linarith only [h]
  have AP : triple θ ≤ s^3*triple F := by
    unfold triple
    rw [← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply Finset.sum_le_sum; intro x _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => bound x t
  have nn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ _ := CubicSiftSamplingMeanAudit.mean_ap_le θ (fun x => (prob_bounds hs hT.le F hF x).1) dbl
    _ = triple θ + avg θ / Fintype.card G := by unfold triple avg; field_simp
    _ ≤ _ := add_le_add AP (div_le_div_of_nonneg_right (clipped_average hs hT F hF hmean).2 nn.le)

theorem odd_doubling {D : ℕ} (p : Fin D → ℕ) [∀ i, NeZero (p i)]
    (odd : ∀ i, Odd (p i)) : Function.Injective (fun t : Group p => t+t) := by
  intro x y h
  funext i
  have units : IsUnit (2 : ZMod (p i)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p i)).mpr (odd i).coprime_two_left
  apply units.mul_left_inj.mp
  simpa only [mul_two,Pi.add_apply] using congrFun h i

def asSet (ω : G → Bool) := Finset.univ.filter (fun x => ω x)
def density (A : Finset G) := (A.card : ℝ)/Fintype.card G

omit [AddCommGroup G] in
theorem realized_density (ω : G → Bool) : CubicSiftSamplingMeanAudit.density ω = density (asSet ω) := by
  classical
  simp [CubicSiftSamplingMeanAudit.density,CubicSiftSamplingMeanAudit.bit,density,asSet]

theorem realized_diff (ω : G → Bool) (t : G) :
    CubicSiftSamplingMeanAudit.diffCount t ω / (density (asSet ω))^2 = CubicSiftLocalAudit.R (asSet ω) t := by
  classical
  have pair (x : G) : CubicSiftSamplingMeanAudit.bit ω x*CubicSiftSamplingMeanAudit.bit ω (x+t)
        = (CubicSiftLocalAudit.pair (asSet ω) x t : ℝ) := by
    cases h : ω x <;> cases h' : ω (x+t) <;> simp [CubicSiftSamplingMeanAudit.bit,CubicSiftLocalAudit.pair,asSet,h,h']
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [CubicSiftSamplingMeanAudit.diffCount,pair,CubicSiftLocalAudit.R,CubicSiftLocalAudit.overlap,
    density, Nat.cast_sum]
  by_cases ha : (asSet ω).card = 0
  · simp [ha]
  · have hc : ((asSet ω).card : ℝ) ≠ 0 := by exact_mod_cast ha
    field_simp

theorem realized_progressions (ω : G → Bool) : CubicSiftSamplingMeanAudit.apCount ω =
    (CubicSiftLocalAudit.rows (asSet ω) : ℝ)/(Fintype.card G : ℝ)^2 := by
  classical
  have point (x t : G) : CubicSiftSamplingMeanAudit.bit ω (x-t)*CubicSiftSamplingMeanAudit.bit ω x*
      CubicSiftSamplingMeanAudit.bit ω (x+t) =
      (CubicSiftLocalAudit.row (asSet ω) (x-t) t : ℝ) := by
    cases h : ω (x-t) <;> cases h' : ω x <;> cases h'' : ω (x+t) <;>
      simp [CubicSiftSamplingMeanAudit.bit,CubicSiftLocalAudit.row,asSet,h,h',h'']
  simp only [CubicSiftSamplingMeanAudit.apCount,point,CubicSiftLocalAudit.rows,Nat.cast_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact (Equiv.subRight t).sum_comp (fun z => (CubicSiftLocalAudit.row (asSet ω) z t : ℝ))

open CubicSiftRoundingScaleAudit

private theorem weighted_mean {D : ℕ} (p : Fin D → ℕ) [∀ i, NeZero (p i)] (f : Group p → ℝ) :
    CubicSiftWeightedInputAudit.mean p f = avg f := by
  unfold CubicSiftWeightedInputAudit.mean avg CubicSiftMomentAudit.mass
  rw [← Finset.mul_sum]
  ring

/-- A single actual subset simultaneously controls all nonzero differences and
the raw, diagonals-included number of ordered three-term progressions. -/
theorem rounded_input (m : ℕ) (hm : 2^30 ≤ m) (p : Fin (m^3) → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 11 ≤ p i) (odd : ∀ i, Odd (p i)) :
    ∃ A : Finset (Group p), A.Nonempty ∧ muL m ≤ density A ∧ density A ≤ s m+ε m ∧
      1+Real.log (1/density A) ≤ 102*(m:ℝ) ∧
      (CubicSiftLocalAudit.rows A : ℝ)/(Fintype.card (Group p):ℝ)^2 < (density A)^3/4 ∧
      ∀ t, t ≠ 0 → (1-(1:ℝ)/2^10)*(1+(1:ℝ)/2^7) ≤ CubicSiftLocalAudit.R A t →
        (1/512:ℝ)*(m:ℝ)^2 ≤ score p t := by
  let F := CubicSiftWeightedInputAudit.weight p (1/(m:ℝ))
  let θ := prob (s m) (T m) F
  let Q : ℝ := Fintype.card (Group p)
  have hm' : (2:ℝ)^30 ≤ m := by exact_mod_cast hm
  have hm4 : 4 ≤ m := by omega
  have hmreal : (4:ℝ) ≤ m := by exact_mod_cast hm4
  have hmpos : (0:ℝ) < m := by linarith
  have hs : 0 < s m := Real.exp_pos _
  have hT : 0 < T m := Real.exp_pos _
  have herr : 0 < ε m := Real.exp_pos _
  have hQ : Real.exp ((m:ℝ)^3) ≤ Q := by
    apply CubicSiftTailAudit.crt_size
    have h : 11^(m^3) ≤ Fintype.card (Group p) := by
      have step := Finset.prod_le_prod' (s:=Finset.univ) (f:=fun _ : Fin (m^3) => 11) (g:=p)
        (fun i _ => hp i)
      simpa [CubicSiftProductMomentAudit.Group,Fintype.card_pi] using step
    dsimp only [Q]
    exact_mod_cast h
  rcases CubicSiftWeightedInputAudit.cubic_input m hm4 p hp with ⟨hF,hav,_,h2,h3,_⟩
  have havg : avg F = 1 := (weighted_mean p F).symm.trans hav
  have hF2 : avg (fun x => (F x)^2) ≤ Real.exp (4*m) := (weighted_mean p _).symm.trans_le h2
  have hF3 : triple F ≤ Real.exp (-2) := h3
  have clipped := clipped_average hs.le hT F hF havg
  have loss : avg (fun x => (F x)^2)/T m ≤ Real.exp (-46*m) := calc
    _ ≤ Real.exp (4*m)/T m := div_le_div_of_nonneg_right hF2 hT.le
    _ = _ := by rw [T,← Real.exp_sub]; congr 1; ring
  have dmean := CubicSiftSamplingMeanAudit.mean_density θ
  change CubicSiftSamplingMeanAudit.expect θ CubicSiftSamplingMeanAudit.density = avg θ at dmean
  have lowexp : s m*(1-Real.exp (-46*m)) ≤ CubicSiftSamplingMeanAudit.expect θ CubicSiftSamplingMeanAudit.density :=
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left loss 1) hs.le).trans clipped.1).trans_eq dmean.symm
  have highexp := dmean.trans_le clipped.2
  have hθ (x) : 0 ≤ θ x ∧ θ x ≤ 1 := by
    refine ⟨(prob_bounds hs.le hT.le F hF x).1,?_⟩
    calc
      _ ≤ s m*T m := mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le
      _ ≤ 1 := by rw [s,T,← Real.exp_add, Real.exp_le_one_iff]; linarith
  obtain ⟨ω,hd,hdiff,ha⟩ := CubicSiftUniformRoundingAudit.rounding θ hθ herr (tails_budget hm' hQ)
  let A := asSet ω
  have dl : muL m ≤ density A := by
    rw [realized_density] at hd
    exact le_of_lt (by change s m*(1-Real.exp (-46*m))-ε m < density (asSet ω); linarith [(abs_lt.mp hd).1])
  have du : density A ≤ s m+ε m := by
    rw [realized_density] at hd
    change density (asSet ω) ≤ _
    linarith [(abs_lt.mp hd).2]
  have dpos := (muL_pos hm').trans_le dl
  have ne : A.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh] at dpos
    simp [density] at dpos
  refine ⟨A, ne, dl, du, log_budget hm' dl, ?_, ?_⟩
  · have eap := progression_expectation hs.le hT F hF havg (odd_doubling p odd)
    have eupper : CubicSiftSamplingMeanAudit.expect θ CubicSiftSamplingMeanAudit.apCount ≤
        (s m)^3*Real.exp (-2)+s m/Q :=
      eap.trans (add_le_add (mul_le_mul_of_nonneg_left hF3 (pow_nonneg hs.le 3)) le_rfl)
    have hb := (div_lt_iff₀ (pow_pos (muL_pos hm') 3)).mp (ap_budget hm' hQ)
    have dc := pow_le_pow_left₀ (muL_pos hm').le dl 3
    have apω := (abs_lt.mp ha).2
    rw [realized_progressions] at apω
    change (CubicSiftLocalAudit.rows A : ℝ)/Q^2 - _ < _ at apω
    change (CubicSiftLocalAudit.rows A : ℝ)/Q^2 < _
    linarith only [apω,eupper,hb,dc]
  · intro t ht high
    by_contra! bad
    have H := pair_expectation hs.le hT.le F hF t ht
    have small : (1/(m:ℝ))^2 ≤ 1/4 := by
      have hi : 1/(m:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hmreal
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(m:ℝ)) hi 2
      nlinarith only [h]
    have form := CubicSiftWeightedInputAudit.correlation_le_score p hp small t
    change CubicSiftWeightedInputAudit.mean p (fun x => F x*F (x+t)) ≤ _ at form
    rw [weighted_mean] at form
    have expo : (1/(m:ℝ))^2*score p t ≤ 1/512 := by
      rw [div_pow,one_pow,one_div_mul_eq_div]
      apply (div_le_iff₀ (sq_pos_of_pos hmpos)).mpr
      linarith
    have corrupper : CubicSiftSamplingMeanAudit.expect θ (CubicSiftSamplingMeanAudit.diffCount t) ≤
        (s m)^2*Real.exp (1/512) :=
      H.trans (mul_le_mul_of_nonneg_left (form.trans (Real.exp_le_exp.mpr expo)) (sq_nonneg _))
    have compare := (abs_lt.mp (hdiff t)).2
    rw [← realized_diff ω t] at high
    have lower := (le_div_iff₀ (sq_pos_of_pos dpos)).mp high
    have monot := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (muL_pos hm').le dl 2)
      (by norm_num : 0 ≤ (1-(1:ℝ)/2^10)*(1+(1:ℝ)/2^7))
    change _ ≤ CubicSiftSamplingMeanAudit.diffCount t ω at lower
    linarith only [lower,monot,compare,corrupper,score_gate hm']

end
end CubicSiftRoundedInputAudit

#print axioms CubicSiftRoundedInputAudit.clipped_average
#print axioms CubicSiftRoundedInputAudit.pair_expectation
#print axioms CubicSiftRoundedInputAudit.progression_expectation
#print axioms CubicSiftRoundedInputAudit.realized_progressions
#print axioms CubicSiftRoundedInputAudit.odd_doubling
#print axioms CubicSiftRoundedInputAudit.rounded_input
