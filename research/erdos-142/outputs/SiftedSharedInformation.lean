import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Finite information costs for a rare event surviving a conditional product test. -/
namespace SiftedSharedInformation
open Real Finset

noncomputable section
variable {ι : Type*} [Fintype ι]

def relativeEntropy (p q : ι → ℝ) : ℝ := ∑ i, p i * log (p i / q i)
def eventMass (p : ι → ℝ) (flag : ι → Bool) : ℝ := ∑ i, if flag i then p i else 0

private theorem variational (p q g : ι → ℝ) (hp : ∀ i, 0≤p i) (hq : ∀ i, 0≤q i)
    (hs : ∀ i, 0<p i → 0<q i) (pn : ∑ i, p i=1)
    (hg : ∀ i, 0<g i) (gn : ∑ i, q i * g i≤1) :
    ∑ i, p i * log (g i) ≤ relativeEntropy p q := by
  have one (i : ι) :
      p i * log (g i) - p i * log (p i/q i) ≤ q i * g i - p i := by
    rcases (hp i).eq_or_lt with z|pos
    · rw [← z]; simp [mul_nonneg (hq i) (hg i).le]
    have qp := hs i pos
    calc
      _ = p i * log (q i*g i/p i) := by
        rw [log_div (mul_pos qp (hg i)).ne' pos.ne', log_mul qp.ne' (hg i).ne', log_div pos.ne' qp.ne']
        ring
      _ ≤ p i * (q i*g i/p i-1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (mul_pos qp (hg i)) pos)) pos.le
      _ = _ := by field_simp
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_sub_distrib,pn] at bound
  unfold relativeEntropy
  linarith

theorem entropy_nonneg (p q : ι → ℝ) (hp : ∀ i, 0≤p i) (hq : ∀ i, 0≤q i)
    (hs : ∀ i, 0<p i → 0<q i) (pn : ∑ i, p i=1) (qn : ∑ i, q i=1) :
    0≤relativeEntropy p q := by
  simpa using variational p q (fun _ => 1) hp hq hs pn (fun _ => one_pos)
    (by simpa using qn.le)

/-- A coupled event of product probability at most exp(-H) costs its
joint probability times H, up to one binary symbol. Zero marginal atoms are allowed. -/
theorem rare_event_cost (p q : ι → ℝ) (flag : ι → Bool) (H : ℝ)
    (hp : ∀ i, 0≤p i) (hq : ∀ i, 0≤q i) (hs : ∀ i, 0<p i → 0<q i)
    (pn : ∑ i, p i=1) (qn : ∑ i, q i=1)
    (rare : eventMass q flag * exp H ≤ 1) :
    eventMass p flag * H ≤ relativeEntropy p q + log 2 := by
  let g (i : ι) : ℝ := (if flag i then exp H else 1)/2
  have gp (i : ι) : 0<g i := by dsimp [g]; split <;> positivity
  have gq : ∑ i, q i * g i ≤ 1 := by
    have one (i : ι) : q i*g i ≤ q i/2+(if flag i then q i else 0)*(exp H/2) := by
      dsimp [g]; split <;> simp_all <;> nlinarith [hq i]
    have v := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
    simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,qn] at v
    exact le_trans v (by change 1/2+ eventMass q flag * (exp H/2) ≤ 1; linarith only [rare])
  have result := variational p q g hp hq hs pn gp gq
  have one (i : ι) : p i * log (g i) = (if flag i then p i else 0)*H - p i*log 2 := by
    dsimp [g]
    split <;> simp [log_div,Real.exp_ne_zero]
    ring
  simp_rw [one] at result
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,pn,one_mul] at result
  unfold eventMass
  linarith

/-- Aggregate rarity only on components with small marginal deficit. The
other components are charged to their expected deficit. -/
theorem transcript_budget {ζ : Type*} [Fintype ζ] (w s k : ζ → ℝ)
    (p q : ζ → ι → ℝ) (flag : ζ → ι → Bool) (τ H loss : ℝ)
    (tw : 0<τ) (hw : 0<H) (el : 0≤loss) (wn : ∑ z, w z=1) (wp : ∀ z, 0≤w z)
    (su : ∀ z, s z≤1) (kp : ∀ z, 0≤k z)
    (pp : ∀ z i, 0≤p z i) (qp : ∀ z i, 0≤q z i) (sp : ∀ z i, 0<p z i → 0<q z i)
    (pn : ∀ z, ∑ i, p z i=1) (qn : ∀ z, ∑ i, q z i=1)
    (survives : ∀ z, k z≤τ → s z≤loss+eventMass (p z) (flag z))
    (rare : ∀ z, k z≤τ → eventMass (q z) (flag z)*exp H≤1) :
    ∑ z, w z*s z ≤ loss+(∑ z, w z*k z)/τ+
      ((∑ z, w z*relativeEntropy (p z) (q z))+log 2)/H := by
  have per (z : ζ) : s z≤loss+k z/τ+(relativeEntropy (p z) (q z)+log 2)/H := by
    by_cases hk : k z≤τ
    · have co := rare_event_cost (p z) (q z) (flag z) H (pp z) (qp z) (sp z) (pn z) (qn z) (rare z hk)
      have hh := (le_div_iff₀ hw).2 co
      linarith only [survives z hk,hh,div_nonneg (kp z) tw.le]
    · have kc : 1≤k z/τ := (le_div_iff₀ tw).2 (by linarith)
      have nn := entropy_nonneg (p z) (q z) (pp z) (qp z) (sp z) (pn z) (qn z)
      have np := div_nonneg (add_nonneg nn (Real.log_nonneg (by norm_num : (1:ℝ)≤2))) hw.le
      linarith only [su z,kc,el,np]
  have b := Finset.sum_le_sum (s:=Finset.univ)
    (fun z _ => mul_le_mul_of_nonneg_left (per z) (wp z))
  calc
    _ ≤ _ := b
    _ = _ := by
      simp only [div_eq_mul_inv,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,wn,one_mul]

#print axioms rare_event_cost
#print axioms transcript_budget
end
end SiftedSharedInformation
