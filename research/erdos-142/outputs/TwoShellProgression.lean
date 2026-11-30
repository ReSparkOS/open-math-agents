import Mathlib.NumberTheory.SumFourSquares
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! An explicit 17-coordinate progression on two selected squared-norm levels. -/
namespace TwoShellProgression

abbrev Point := Fin 17 → ℤ
def normSq (x : Point) : ℤ := ∑ i, (x i)^2
def InCube (m : ℕ) (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ m

private theorem four_le {a b c d w : ℕ} (h : a^2+b^2+c^2+d^2 ≤ w^2) :
    a ≤ w ∧ b ≤ w ∧ c ≤ w ∧ d ≤ w := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp <;> omega

private def rowPoint (t bit u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ sign : ℤ) : Point :=
  ![t+u₀,t-u₀,t+u₁,t-u₁,t+u₂,t-u₂,t+u₃,t-u₃,
    t+sign*v₀,t-sign*v₀,t+sign*v₁,t-sign*v₁,
    t+sign*v₂,t-sign*v₂,t+sign*v₃,t-sign*v₃,t+bit]

private theorem norm_row (t bit u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ s : ℤ) :
    normSq (rowPoint t bit u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ s) =
    17*t^2 + 2*t*bit + bit^2 + 2*(u₀^2+u₁^2+u₂^2+u₃^2) +
      2*s^2*(v₀^2+v₁^2+v₂^2+v₃^2) := by
  simp [normSq,rowPoint,Fin.sum_univ_succ]
  ring

private theorem cube_row {m t w bit u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ s : ℤ}
    (tw : w ≤ t) (tm : t+w ≤ m) (bt : 0 ≤ bit) (bm : t+bit ≤ m)
    (u0 : 0 ≤ u₀ ∧ u₀ ≤ w) (u1 : 0 ≤ u₁ ∧ u₁ ≤ w)
    (u2 : 0 ≤ u₂ ∧ u₂ ≤ w) (u3 : 0 ≤ u₃ ∧ u₃ ≤ w)
    (v0 : 0 ≤ v₀ ∧ v₀ ≤ w) (v1 : 0 ≤ v₁ ∧ v₁ ≤ w)
    (v2 : 0 ≤ v₂ ∧ v₂ ≤ w) (v3 : 0 ≤ v₃ ∧ v₃ ≤ w)
    (sign : s = -1 ∨ s = 0 ∨ s = 1) :
    ∀ i, 0 ≤ rowPoint t bit u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ s i ∧
        rowPoint t bit u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ s i ≤ m := by
  intro i
  rcases sign with rfl | rfl | rfl <;> fin_cases i <;> simp [rowPoint] <;> omega

theorem two_shell_progression (m t w bit f k : ℕ)
    (tw : w ≤ t) (tm : t+w ≤ m) (bb : bit ≤ 1) (bm : t+bit ≤ m)
    (fsmall : f ≤ w^2) (ksmall : k ≤ w^2) (kpos : 0 < k) :
    ∃ x y z : Point,
      InCube m x ∧ InCube m y ∧ InCube m z ∧ x ≠ z ∧
      (∀ i, x i+z i=2*y i) ∧
      normSq y = (17*(t:ℤ)^2 + bit*(2*(t:ℤ)+1) + 2*f) ∧
      normSq x = normSq y + 2*k ∧ normSq z = normSq y + 2*k := by
  obtain ⟨u₀,u₁,u₂,u₃,hu⟩ := Nat.sum_four_squares f
  obtain ⟨v₀,v₁,v₂,v₃,hv⟩ := Nat.sum_four_squares k
  obtain ⟨hu0,hu1,hu2,hu3⟩ := four_le (hu.le.trans fsmall)
  obtain ⟨hv0,hv1,hv2,hv3⟩ := four_le (hv.le.trans ksmall)
  let p : ℤ → Point := fun s => rowPoint t bit u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ s
  have hc (s : ℤ) (hs : s = -1 ∨ s = 0 ∨ s = 1) : InCube m (p s) := by
    apply cube_row (w:=(w:ℤ)) (by exact_mod_cast tw) (by exact_mod_cast tm)
      (by positivity) (by exact_mod_cast bm) <;> try exact hs
    all_goals constructor <;> omega
  have row (i : Fin 17) : p (-1) i + p 1 i = 2*p 0 i := by
    fin_cases i <;> simp [p,rowPoint] <;> ring
  have hU : (u₀:ℤ)^2+u₁^2+u₂^2+u₃^2 = f := by exact_mod_cast hu
  have hV : (v₀:ℤ)^2+v₁^2+v₂^2+v₃^2 = k := by exact_mod_cast hv
  have hs (s : ℤ) : normSq (p s) =
      17*(t:ℤ)^2 + 2*t*bit + (bit:ℤ)^2 + 2*f + 2*s^2*k := by
    dsimp only [p]; rw [norm_row,hU,hV]
  have left : normSq (p (-1)) = normSq (p 0) + 2*k := by rw [hs,hs]; ring
  have right : normSq (p 1) = normSq (p 0) + 2*k := by rw [hs,hs]; ring
  refine ⟨p (-1),p 0,p 1,hc _ (by decide),hc _ (by decide),hc _ (by decide),?_,row,?_,left,right⟩
  · intro h
    have eq : p (-1) = p 0 := by funext i; have := row i; have := congrFun h i; omega
    have := congrArg normSq eq
    omega
  · have hb : bit = 0 ∨ bit = 1 := by omega
    rcases hb with h | h <;> rw [hs,h] <;> push_cast <;> ring

#print axioms two_shell_progression

theorem every_even_gap (m t w R k : ℕ) (tw : w ≤ t) (tm : t+w ≤ m)
    (margin : 34*(t+1) ≤ w^2)
    (Rlo : 17*(t+1)^2 ≤ R) (Rhi : R < 17*(t+2)^2)
    (kpos : 0 < k) (ksmall : k ≤ w^2) :
    ∃ x y z : Point,
      InCube m x ∧ InCube m y ∧ InCube m z ∧ x ≠ z ∧
      (∀ i, x i+z i=2*y i) ∧ normSq y = (R:ℤ) ∧
      normSq x = normSq y + 2*k ∧ normSq z = normSq y + 2*k := by
  have base : 17*t^2 ≤ R := (show 17*t^2 ≤ 17*(t+1)^2 by gcongr; omega).trans Rlo
  let diff := R-17*t^2
  have recombine : diff+17*t^2 = R := Nat.sub_add_cancel base
  have dlo : 2*t+1 ≤ diff := by nlinarith only [Rlo,recombine]
  have dhi : diff < 68*(t+1) := by nlinarith only [Rhi,recombine]
  let bit := diff%2
  let f := (diff-bit*(2*t+1))/2
  have bb : bit ≤ 1 := by dsimp [bit]; omega
  have hb : bit = 0 ∨ bit = 1 := by omega
  have parity (q : ℕ) (he : bit = q) : diff%2 = q := he
  have fill : 2*f+bit*(2*t+1) = diff := by
    rcases hb with h | h
    · have hq := parity 0 h
      dsimp only [f]; rw [h]; simp; omega
    · have hq := parity 1 h
      dsimp only [f]; rw [h]; simp; omega
  have fsmall : f ≤ w^2 := by omega
  have wpos : 1 ≤ w := by
    cases w with
    | zero => norm_num at ksmall; omega
    | succ w => omega
  obtain ⟨x,y,z,hx,hy,hz,ne,row,mid,l,r⟩ :=
    two_shell_progression m t w bit f k tw tm bb (by omega) fsmall ksmall kpos
  refine ⟨x,y,z,hx,hy,hz,ne,row,mid.trans ?_,l,r⟩
  exact_mod_cast (by omega : 17*t^2 + bit*(2*t+1) + 2*f = R)

#print axioms every_even_gap
end TwoShellProgression
