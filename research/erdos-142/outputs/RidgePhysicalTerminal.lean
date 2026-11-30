import HorizonRidgeGeometry

namespace HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt ModRow lift)
noncomputable section
variable {f : HorizonRidgeParameters.Data}

/-- A zero-tag site admitted along the physical roof lies less than one trim
from the b=0 boundary and strictly beyond a=1/4. -/
theorem physical_zero_location {w : Pt} (hw : f.strip w) (patch : f.scorePatch w)
    (physical : f.roof (a w/2) = f.L-a w/2) : b w < f.e ∧ 1/4 < a w := by
  have roofH : f.roof (a w/2) ≤ f.H := (min_le_right ..).trans (min_le_left ..)
  rw [physical] at roofH
  have high : 1/4 < a w := by
    dsimp [H,h,V] at roofH
    linarith only [roofH,f.Lhi]
  have cap := hw.2.2.2.1
  have cpos : 0 < f.C-a w := by dsimp [C]; linarith only [cap,f.Llo,f.ehi]
  have pos : 0 < f.L-a w/2 := by linarith only [cap,f.Llo]
  have prodpos := mul_pos (mul_pos f.epos pos) cpos
  change (1+f.e)*f.roof (a w/2)*(f.C-a w) < f.n w*(f.C-a w/2) at patch
  rw [physical] at patch
  have n : f.n w = f.L-a w-b w := by unfold n a RefinedRowGeometry.a b; ring
  rw [n] at patch
  have key : b w*(f.C-a w/2) < f.e*(a w/2) := by
    dsimp [C] at patch prodpos ⊢
    nlinarith only [patch,prodpos]
  have step : a w/2 < f.C-a w/2 := by linarith only [cpos]
  have right := mul_lt_mul_of_pos_left step f.epos
  have den : 0 < f.C-a w/2 := by linarith only [step,high]
  exact ⟨(mul_lt_mul_iff_left₀ den).mp (key.trans right),high⟩

/-- On the physical branch of the zero-tag admission rule, the site cannot
be the new middle of any subsequent old/new/new mixed triple, for any tags. -/
theorem physical_zero_terminal {patch : Pt → Prop} {p w z : Pt} {i j u v : ℤ}
    (hp : f.P p) (hw : f.Q patch w u v) (hz : f.Q patch z i j)
    (score : f.scorePatch w) (physical : f.roof (a w/2) = f.L-a w/2)
    (row : ModRow p (lift w u v) (lift z i j)) : False := by
  obtain ⟨near,high⟩ := physical_zero_location hw.1 score physical
  by_cases odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)
  · obtain ⟨_,mode⟩ := mixed_odd hp hz hw odd row
    rcases mode with ⟨_,wall⟩|⟨_,low⟩
    · have bz : 0 ≤ b z := by unfold b; linarith only [hz.1.1.2.2.2]
      linarith only [near,wall,bz,f.epos]
    · have eq : f.n w = f.L-a w-b w := by unfold n a RefinedRowGeometry.a b; ring
      dsimp [K,H,h,V,D] at low
      linarith only [eq,low,near,hw.1.2.2.2.1,f.ehi,f.Lhi]
  · rcases hz.2 with o|o|⟨rfl,rfl,_⟩
    · exact odd (Or.inl o)
    · exact odd (Or.inr o)
    · have dbl := mixed_zero hp hz hw row
      linarith only [dbl,high,hz.1.2.2.2.1]

#print axioms physical_zero_location
#print axioms physical_zero_terminal
end
end HorizonRidgeParameters.Data
