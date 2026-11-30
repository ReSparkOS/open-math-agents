import RidgePhysicalTerminal

namespace HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt ModRow lift)
noncomputable section
variable {f : HorizonRidgeParameters.Data}

/-- Away from the physical roof, a zero-tag endpoint starts above one quarter
of the absolute strip height. This bound is uniform in the trim. -/
theorem zero_above_quarter {w : Pt} (hw : f.strip w) (hs : f.scorePatch w)
    (nonphys : f.roof (a w/2) ≠ f.L-a w/2) : f.H/4 < f.n w := by
  have A := hw.2.2.2.1
  have xlim : a w ≤ 53/125 := by
    by_contra! big
    apply nonphys
    apply min_eq_left
    apply le_min
    · dsimp [H,h,V]; linarith only [big,f.Llo]
    · apply le_trans _ (le_max_right ..)
      dsimp [h,start,T]
      linarith only [big,f.Llo,f.δlo,f.ehi]
  have floor : f.h ≤ f.roof (a w/2) := by
    apply le_min
    · dsimp [h]; linarith only [A,f.Lhi]
    · exact le_min (by dsimp [H,V]; linarith only [f.Lhi]) (le_max_left ..)
  have ratio : (5/12)*(f.C-a w/2) ≤ f.C-a w := by
    dsimp [C]; linarith only [xlim,f.Llo,f.ehi]
  have hpos : 0≤f.h := by dsimp [h]; linarith only [f.Llo]
  have cpos : 0 < f.C-a w := by dsimp [C]; linarith only [A,f.Llo,f.ehi]
  have den : 0 < f.C-a w/2 := by dsimp [C]; linarith only [A,f.Llo,f.ehi]
  have major : f.h ≤ (1+f.e)*f.roof (a w/2) := by
    nlinarith only [floor,mul_nonneg f.epos.le (hpos.trans floor)]
  have t := (mul_le_mul_of_nonneg_left ratio hpos).trans
    (mul_le_mul_of_nonneg_right major cpos.le)
  have adm : (1+f.e)*f.roof (a w/2)*(f.C-a w) < f.n w*(f.C-a w/2) := hs
  have lower : (5/12)*f.h < f.n w := by
    apply (mul_lt_mul_iff_left₀ den).mp
    linarith only [t.trans_lt adm]
  dsimp [H,h,V] at lower ⊢
  linarith only [lower,f.Llo,f.Lhi]

/-- There cannot be two consecutive odd-endpoint mixed steps starting at a
point admitted by the zero-tag score predicate. The middle tags are arbitrary. -/
theorem no_double_odd_after_zero {patch : Pt → Prop} {w u v p q : Pt}
    {i₀ j₀ i₁ j₁ i₂ j₂ i₃ j₃ : ℤ} (hs : f.scorePatch w)
    (hw : f.Q patch w i₀ j₀) (hu : f.Q patch u i₁ j₁) (hu' : f.Q patch u i₂ j₂)
    (hv : f.Q patch v i₃ j₃) (hp : f.P p) (hq : f.P q)
    (odd₁ : (i₁=1 ∧ j₁=0) ∨ (i₁=0 ∧ j₁=1))
    (odd₂ : (i₃=1 ∧ j₃=0) ∨ (i₃=0 ∧ j₃=1))
    (r : ModRow p (lift w i₀ j₀) (lift u i₁ j₁))
    (s : ModRow q (lift u i₂ j₂) (lift v i₃ j₃)) : False := by
  by_cases eq : f.roof (a w/2) = f.L-a w/2
  · exact physical_zero_terminal hp hw hu hs eq r
  have first := (mixed_odd hp hu hw odd₁ r).1
  have second := (mixed_odd hq hv hu' odd₂ s).1
  linarith only [zero_above_quarter hw.1 hs eq,first,second,hv.1.2.2.1]

#print axioms zero_above_quarter
#print axioms no_double_odd_after_zero
end
end HorizonRidgeParameters.Data
