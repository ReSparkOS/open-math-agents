import RidgeNoDoubleOdd

namespace HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt ModRow lift)
noncomputable section
variable {f : HorizonRidgeParameters.Data}

def lowerTurn (f : HorizonRidgeParameters.Data) := 2*f.C/3
def upperTurn (f : HorizonRidgeParameters.Data) := 2*(f.L-f.H)

/-- Every continuing zero-to-odd turn comes from the constant upper roof. -/
theorem turn_window {w z p : Pt} {i j k l : ℤ} {patch : Pt → Prop}
    (hs : f.scorePatch w) (hw : f.Q patch w i j) (hz : f.Q patch z k l)
    (hp : f.P p) (odd : (k=1 ∧ l=0) ∨ (k=0 ∧ l=1))
    (r : ModRow p (lift w i j) (lift z k l)) :
    f.lowerTurn < a w ∧ a w < f.upperTurn ∧ f.roof (a w/2) = f.H ∧ 4*f.e≤2*b w-b z := by
  have A := hw.1.2.2.2.1
  have az : 0≤a w := by unfold a RefinedRowGeometry.a; linarith only [hw.1.1.2.1]
  have cp : 0 < f.C-a w := by dsimp [C]; linarith only [f.Llo,A,f.ehi]
  have dp : 0 < f.C-a w/2 := by linarith
  have high : 0 < f.H := by dsimp [H,h,V]; linarith only [f.Llo]
  have HH : 3*f.H < 2*f.C := by dsimp [H,h,V,C]; linarith only [f.Lhi,f.ehi]
  have intercept : f.H/2 < f.h-f.start := by
    dsimp [H,h,V,start,T]; linarith only [f.Llo,f.δlo,f.ehi]
  have small : f.n w < f.H/2 := by
    linarith only [(mixed_odd hp hz hw odd r).1,hz.1.2.2.1]
  have np : f.roof (a w/2) ≠ f.L-a w/2 := fun eq => physical_zero_terminal hp hw hz hs eq r
  have rf : f.roof (a w/2) = min f.H (f.shoulder (a w/2)) := by
    exact min_eq_right (le_of_not_ge (fun h => np (min_eq_left h)))
  have sh : f.H/2+a w/2 ≤ f.shoulder (a w/2) := by
    exact (by linarith only [intercept] : f.H/2+a w/2 ≤ f.h+a w/2-f.start).trans (le_max_right ..)
  have rfpos : 0 ≤ f.roof (a w/2) := by rw [rf]; exact le_min high.le (by linarith only [sh,az,high])
  change (1+f.e)*f.roof (a w/2)*(f.C-a w) < f.n w*(f.C-a w/2) at hs
  have rel : f.roof (a w/2)*(f.C-a w) < (f.H/2)*(f.C-a w/2) := by
    have h := mul_lt_mul_of_pos_right small dp
    nlinarith only [hs,h,mul_nonneg (mul_nonneg f.epos.le rfpos) cp.le]
  have big : f.lowerTurn < a w := by
    by_contra! low
    unfold lowerTurn at low
    rcases le_total f.H (f.shoulder (a w/2)) with h|h
    · rw [rf,min_eq_left h] at rel
      nlinarith only [rel,mul_nonneg high.le (show 0≤2*f.C-3*a w by linarith only [low])]
    · rw [rf,min_eq_right h] at rel
      have prod := mul_le_mul_of_nonneg_right sh cp.le
      nlinarith only [prod,rel,mul_nonneg az (show 0≤f.C-a w-f.H/2 by linarith only [low,HH])]
  have roof : f.roof (a w/2)=f.H := by
    rw [rf,min_eq_left]
    dsimp [lowerTurn] at big
    linarith only [sh,big,HH]
  have upper : a w < f.upperTurn := by
    have h := lt_of_le_of_ne (show f.roof (a w/2) ≤ f.L-a w/2 from min_le_left ..) np
    unfold upperTurn
    linarith only [h,roof]
  refine ⟨big,upper,roof,?_⟩
  rcases (mixed_odd hp hz hw odd r).2 with ⟨_,wall⟩|⟨_,low⟩
  · exact wall
  · have q := zero_above_quarter hw.1 (show f.scorePatch w from hs) np
    dsimp [K,H,h,V,D] at q low
    linarith only [q,low,f.Lhi]

/-- A zero/odd/zero segment advances the horizontal coordinate by a quantity
controlling both its distance from the two critical levels and the trim. -/
theorem turn_advance {patch : Pt → Prop} {w z v p q : Pt} {i j k l k' l' : ℤ}
    (hs : f.scorePatch w) (hw : f.Q patch w i j)
    (hz : f.Q patch z k l) (hz' : f.Q patch z k' l') (hv : f.Q patch v 0 0)
    (hp : f.P p) (hq : f.P q) (odd : (k=1 ∧ l=0) ∨ (k=0 ∧ l=1))
    (r : ModRow p (lift w i j) (lift z k l)) (s : ModRow q (lift z k' l') (lift v 0 0)) :
    (a w-f.lowerTurn)*(f.upperTurn-a w) + f.e < a v-a w := by
  obtain ⟨leA,au,roof,wall⟩ := turn_window hs hw hz hp odd r
  have dbl := mixed_zero hq hv hz' s
  have n (p : Pt) : f.n p=f.L-a p-b p := by unfold n a RefinedRowGeometry.a b; ring
  have wall' : 4*f.e ≤ 2*(f.L-a w-f.n w) - (f.L-a z-f.n z) := by
    linarith only [wall,n w,n z]
  have delta : 3*a w-2*f.L+4*f.n w-2*f.H+8*f.e < a v-a w := by
    linarith only [wall',dbl,hz.1.2.2.1]
  have A := hw.1.2.2.2.1
  have nonneg : 0 ≤ a w := by unfold a RefinedRowGeometry.a; linarith only [hw.1.1.2.1]
  have Cpos : 0<f.C-a w := by dsimp [C]; linarith only [f.Llo,A,f.ehi]
  have den : 0<f.C-a w/2 := by linarith
  have Hpos : 0<f.H := by dsimp [H,h,V]; linarith only [f.Llo]
  change (1+f.e)*f.roof (a w/2)*(f.C-a w) < f.n w*(f.C-a w/2) at hs
  rw [roof] at hs
  have price := mul_pos (mul_pos f.epos Hpos) Cpos
  have advances := mul_lt_mul_of_pos_right delta den
  have arg : (3*a w-2*f.C)*(f.L-a w/2-f.H) + 5*f.e*(f.C-a w/2) <
      (a v-a w)*(f.C-a w/2) := by
    have gap : 0≤f.C-a w/2-(3*a w-2*f.C) := by
      have top := au
      dsimp [upperTurn,H,h,V] at top
      dsimp [C]; linarith only [f.Llo,f.ehi,top]
    dsimp [C] at advances hs price gap ⊢
    nlinarith only [advances,hs,price,mul_nonneg f.epos.le gap]
  have fac : (a w-f.lowerTurn)*(f.upperTurn-a w) ≤
      ((a w-f.lowerTurn)*(f.upperTurn-a w))*(3/2)/(f.C-a w/2) := by
    apply (le_div_iff₀ den).2
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr leA.le) (sub_nonneg.mpr au.le))
    dsimp [C]; linarith only [nonneg,f.Lhi,f.epos]
  have scaled := (le_div_iff₀ den).mp fac
  apply (mul_lt_mul_iff_left₀ den).mp
  dsimp [lowerTurn,upperTurn] at scaled ⊢
  nlinarith only [arg,scaled,mul_pos f.epos den]

#print axioms turn_window
#print axioms turn_advance
end
end HorizonRidgeParameters.Data
