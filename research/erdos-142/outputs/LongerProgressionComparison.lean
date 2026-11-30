import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import HorizonGateHeadline

/-! FormalConjectures/ErdosProblems/142.lean abbreviates
`Erdos142.r` to the imported `Set.IsAPOfLengthFree.maxCard`.
The interval comparison below includes N = 0. -/

open Filter Real
open scoped Topology

namespace LongerProgressionComparison

theorem free_of_three {S : Set ℕ} (hS : ThreeAPFree S) {k : ℕ} (hk : 3 ≤ k) :
    S.IsAPOfLengthFree k := by
  intro T hT hAP
  obtain ⟨a,d,hcard,heq⟩ := hAP
  have hm (j : ℕ) (hj : j < k) : a+j • d ∈ T := by
    rw [heq]
    exact ⟨j, by exact_mod_cast hj, rfl⟩
  have h0 : a ∈ S := hT (by simpa using hm 0 (by omega))
  have h1 : a+d ∈ S := hT (by simpa using hm 1 (by omega))
  have h2 : a+(d+d) ∈ S := hT (by simpa [two_mul] using hm 2 (by omega))
  have he := hS h0 h1 h2 (by omega)
  have hd : d=0 := by omega
  subst d
  have single : T = {a} := by
    apply Set.Subset.antisymm
    · rw [heq]
      rintro x ⟨j,hj,rfl⟩
      simp
    · exact Set.singleton_subset_iff.mpr (by simpa using hm 0 (by omega))
  rw [single] at hcard
  simpa using hcard.symm.le

private theorem increasing_triple {S : Set ℕ} (hf : S.IsAPOfLengthFree 3)
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a < b) (hr : a+c=b+b) : False := by
  have hbc : b < c := by omega
  have hac : a < c := by omega
  have hsub : ({a,b,c} : Set ℕ) ⊆ S := by
    intro x hx
    rcases hx with rfl | rfl | hx
    · exact ha
    · exact hb
    · exact (show x=c from hx) ▸ hc
  have hprog : ({a,b,c} : Set ℕ).IsAPOfLength 3 := by
    refine ⟨a,b-a,?_,?_⟩
    · simp [Finset.card_insert_of_notMem, hab.ne, hbc.ne, hac.ne]
    · ext x
      constructor
      · rintro (rfl | rfl | hx)
        · exact ⟨0,by norm_num,by simp⟩
        · exact ⟨1,by norm_num,by simp; omega⟩
        · have hx' : x=c := hx
          subst x
          exact ⟨2,by norm_num,by simp; omega⟩
      · rintro ⟨j,hj,rfl⟩
        have hj' : j < 3 := by exact_mod_cast hj
        interval_cases j <;> simp <;> omega
  have := hf _ hsub hprog
  norm_num at this

theorem three_iff {S : Set ℕ} : S.IsAPOfLengthFree 3 ↔ ThreeAPFree S := by
  constructor
  · intro h a ha b hb c hc hr
    rcases lt_trichotomy a b with hlt | he | hgt
    · exact (increasing_triple h ha hb hc hlt hr).elim
    · exact he
    · exact (increasing_triple h hc hb ha (by omega) (by omega)).elim
  · exact fun h => free_of_three h (k:=3) le_rfl

private theorem interval_roth (N : ℕ) :
    addRothNumber (Finset.Icc 1 N) = rothNumberNat N := by
  have eq : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [eq,addRothNumber_Ico]
  simp

theorem roth_le_longer (N k : ℕ) (hk : 3 ≤ k) :
    rothNumberNat N ≤ Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨S,hsub,hcard,hf⟩ := addRothNumber_spec (Finset.Icc 1 N)
  rw [← interval_roth N, ← hcard]
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card,?_⟩
    rintro n ⟨T,ht,_,rfl⟩
    exact Finset.card_le_card ht
  · exact ⟨S,hsub,free_of_three hf hk,rfl⟩

theorem length_three_eq (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := by
  refine le_antisymm ?_ (roth_le_longer N 3 le_rfl)
  rw [← interval_roth N]
  apply csSup_le
  · obtain ⟨S,hsub,_,hf⟩ := addRothNumber_spec (Finset.Icc 1 N)
    exact ⟨S.card,S,hsub,three_iff.mpr hf,rfl⟩
  · rintro n ⟨S,hsub,hf,rfl⟩
    exact (three_iff.mp hf).le_addRothNumber hsub

/-- A single eventual cutoff works simultaneously for all lengths k ≥ 3. -/
theorem eventual_all_lengths : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 3 ≤ k →
    (N:ℝ)*(2:ℝ)^(-2.6398037150075010*sqrt (logb 2 N)) ≤
      (Set.IsAPOfLengthFree.maxCard k N : ℝ) := by
  filter_upwards [HorizonGateHeadline.explicit_integer_lower_bound] with N h
  intro k hk
  exact h.trans (by exact_mod_cast roth_le_longer N k hk)

#print axioms free_of_three
#print axioms three_iff
#print axioms roth_le_longer
#print axioms length_three_eq
#print axioms eventual_all_lengths

end LongerProgressionComparison
