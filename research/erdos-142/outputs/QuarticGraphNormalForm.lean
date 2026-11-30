import QuarticGraphHessian
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! Coordinate normalization for every binary polynomial with a nonzero quartic part. -/

namespace QuarticGraphNormalForm

open QuarticGraphHessian

variable {K : Type*} [Field K]

structure Full (K : Type*) extends Coeff K where
  B : K

def fullValue (s : Full K) (x y : K) := value s.toCoeff x y + s.B*x^3*y

def rowFree (s : Full K) : Prop :=
  ∀ v w : K, (v ≠ 0 ∨ w ≠ 0) → ∀ x y,
    fullValue s (x+v) (y+w)+fullValue s (x-v) (y-w)-2*fullValue s x y ≠ 0

def shear (s : Full K) (t : K) : Full K where
  A := s.A
  B := s.B + 4*s.A*t
  C := s.C+3*s.B*t+6*s.A*t^2
  D := s.D+2*s.C*t+3*s.B*t^2+4*s.A*t^3
  E := s.E+s.D*t+s.C*t^2+s.B*t^3+s.A*t^4
  a := s.a
  b := s.b+3*s.a*t
  c := s.c+2*s.b*t+3*s.a*t^2
  d := s.d+s.c*t+s.b*t^2+s.a*t^3
  J := s.J
  L := s.L+2*s.J*t
  M := s.M+s.L*t+s.J*t^2
  f := s.f
  g := s.g+s.f*t
  h := s.h

def swap (s : Full K) : Full K where
  A := s.E
  B := s.D
  C := s.C
  D := s.B
  E := s.A
  a := s.d
  b := s.c
  c := s.b
  d := s.a
  J := s.M
  L := s.L
  M := s.J
  f := s.g
  g := s.f
  h := s.h

private theorem value_shear (s : Full K) (t x y : K) :
    fullValue (shear s t) x y = fullValue s (x+t*y) y := by
  unfold fullValue value shear
  ring

private theorem value_swap (s : Full K) (x y : K) :
    fullValue (swap s) x y = fullValue s y x := by
  unfold fullValue value swap
  ring

private theorem free_shear (s : Full K) (t : K) (hs : rowFree s) : rowFree (shear s t) := by
  intro v w hw x y
  simp only [value_shear]
  have step : v+t*w≠0 ∨ w≠0 := by
    by_cases h : w=0
    · exact Or.inl (by simpa [h] using hw.resolve_right (not_not.mpr h))
    · exact Or.inr h
  convert hs (v+t*w) w step (x+t*y) y using 1; congr 3 <;> ring

private theorem free_swap (s : Full K) (hs : rowFree s) : rowFree (swap s) := by
  intro v w hw x y
  simp only [value_swap]
  exact hs w v hw.symm y x

private theorem not_free_on_axis [Fintype K] (odd : Fintype.card K % 2 = 1)
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (s : Full K) (hA : s.A≠0) : ¬rowFree s := by
  intro hs
  let t := -s.B / (4*s.A)
  have h4 : (4:K) ≠ 0 := by convert pow_ne_zero 2 h2 using 1; ring
  have vanish : (shear s t).B = 0 := by
    change s.B+4*s.A*t=0
    dsimp [t]
    rw [mul_comm (4*s.A),div_mul_cancel₀ _ (mul_ne_zero h4 hA),add_neg_cancel]
  obtain ⟨v,w,x,y,hn,he⟩ := normalized_graph_has_row odd h2 h3 (shear s t).toCoeff hA
  apply free_shear s t hs v w hn x y
  simpa [fullValue,vanish,diff] using he

/-- No binary polynomial with any nonzero homogeneous quartic coefficient can
have a graph without proper progressions, in odd finite characteristic other than three. -/
theorem full_binary_quartic_has_row [Fintype K] (odd : Fintype.card K % 2 = 1)
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (s : Full K)
    (quartic : s.A≠0 ∨ s.B≠0 ∨ s.C≠0 ∨ s.D≠0 ∨ s.E≠0) :
    ∃ v w x y : K, (v≠0 ∨ w≠0) ∧
      fullValue s (x+v) (y+w)+fullValue s (x-v) (y-w)=2*fullValue s x y := by
  by_contra! hh
  have hs : rowFree s := fun v w hn x y => sub_ne_zero.mpr (hh v w x y hn)
  by_cases hA : s.A=0
  · have hz (t : K) : s.E+s.D*t+s.C*t^2+s.B*t^3+s.A*t^4=0 := by
      by_contra hn
      exact not_free_on_axis odd h2 h3 (swap (shear s t)) hn
        (free_swap _ (free_shear s t hs))
    have he : s.E=0 := by simpa using hz 0
    have r (t : K) : s.D*t+s.C*t^2+s.B*t^3=0 := by simpa [he,hA] using hz t
    have hc : s.C=0 := by
      apply (mul_eq_zero.mp (_ : 2*s.C=0)).resolve_left h2
      linear_combination r 1 + r (-1)
    have hb : s.B=0 := by
      have h6 : (6:K)≠0 := by convert mul_ne_zero h2 h3 using 1; ring
      apply (mul_eq_zero.mp (_ : 6*s.B=0)).resolve_left h6
      linear_combination r 2 - 2*r 1 - 2*hc
    have hd : s.D=0 := by simpa [hb,hc] using r 1
    simp [hA,hb,hc,hd,he] at quartic
  · exact not_free_on_axis odd h2 h3 s hA hs

/-- The graph in two input coordinates and one output coordinate, as a set. -/
def graph (s : Full K) : Set ((K × K) × K) :=
  Set.range (fun z : K × K => (z, fullValue s z.1 z.2))

/-- For every prime p ≥ 5, the actual graph of any scalar binary polynomial of
exact degree four fails Mathlib's three-term progression-freeness predicate. -/
theorem prime_quartic_graph_not_threeAPFree {p : ℕ} [hp : Fact p.Prime] (large : 5 ≤ p)
    (s : Full (ZMod p)) (quartic : s.A≠0 ∨ s.B≠0 ∨ s.C≠0 ∨ s.D≠0 ∨ s.E≠0) :
    ¬ThreeAPFree (graph s) := by
  have hchar (n : ℕ) (hn : 0<n) (hlt : n<p) : (n : ZMod p) ≠ 0 := by
    exact fun h => (Nat.not_dvd_of_pos_of_lt hn hlt) ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h2 : (2 : ZMod p)≠0 := hchar 2 (by decide) (by omega)
  have h3 : (3 : ZMod p)≠0 := hchar 3 (by decide) (by omega)
  have odd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact (hp.1.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨v,w,x,y,hs,hr⟩ := full_binary_quartic_has_row odd h2 h3 s quartic
  let g := fun a b : ZMod p => ((a,b),fullValue s a b)
  have ing (a b : ZMod p) : g a b ∈ graph s := ⟨(a,b),rfl⟩
  have mid : g (x+v) (y+w) + g (x-v) (y-w) = g x y + g x y := by
    apply Prod.ext
    · exact Prod.ext (by change (x+v)+(x-v)=x+x; ring) (by change (y+w)+(y-w)=y+y; ring)
    · exact hr.trans (two_mul _)
  intro free
  have eqg := free (ing (x+v) (y+w)) (ing x y) (ing (x-v) (y-w)) mid
  have eq := congrArg Prod.fst eqg
  rcases hs with hv | hw
  · apply hv
    have ex := congrArg Prod.fst eq
    change x+v=x at ex
    linear_combination ex
  · apply hw
    have ey := congrArg Prod.snd eq
    change y+w=y at ey
    linear_combination ey

#print axioms full_binary_quartic_has_row
#print axioms prime_quartic_graph_not_threeAPFree

end QuarticGraphNormalForm
