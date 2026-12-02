import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2.H1 := by
  classical
  intro r d S
  induction S using Finset.induction_on generalizing d with
  | empty =>
    intro _ h
    exact ⟨r, by simpa using h, ∅, Finset.Subset.refl _, by simp⟩
  | insert q S hqS ih =>
    intro hS h
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ x ∈ S, x.Prime := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hqS] at h
    have h' : r ∣ (d * q) * ∏ x ∈ S, x := by
      have e : (d * q) * ∏ x ∈ S, x = d * (q * ∏ x ∈ S, x) := by ring
      rw [e]; exact h
    obtain ⟨u, hu, T, hT, hr⟩ := ih (d * q) hS' h'
    by_cases hqu : q ∣ u
    · obtain ⟨u', rfl⟩ := hqu
      have hu' : u' ∣ d := by
        have : q * u' ∣ q * d := by
          have e : d * q = q * d := by ring
          rw [e] at hu; exact hu
        exact Nat.dvd_of_mul_dvd_mul_left hq.pos this
      refine ⟨u', hu', insert q T, ?_, ?_⟩
      · exact Finset.insert_subset_insert q hT
      · have hqT : q ∉ T := fun hm => hqS (hT hm)
        rw [Finset.prod_insert hqT, hr]; ring
    · have hu' : u ∣ d := by
        have hc : Nat.Coprime u q := (Nat.Prime.coprime_iff_not_dvd hq).2 hqu |>.symm
        exact hc.dvd_of_dvd_mul_right hu
      exact ⟨u, hu', T, hT.trans (Finset.subset_insert q S), hr⟩
