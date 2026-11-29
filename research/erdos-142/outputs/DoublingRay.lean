import Mathlib.Tactic
import Mathlib.FieldTheory.ChevalleyWarning

/-! An interpolation obstruction for the true, unordered integer progression
relation in ternary digits. The boundary at a zero argument is the union of
two ordinary integer doubling rays. -/

namespace DoublingRay
open MvPolynomial

abbrev F := ZMod 3

def value : ℕ → (ℕ → F) → ℕ
  | 0, _ => 0
  | d+1, x => value d x + 3^d * (x d).val

private theorem trits : ∀ a : F, a=0 ∨ a=1 ∨ a=2 := by decide

private theorem value_lt (d : ℕ) (x : ℕ → F) : value d x < 3^d := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    rw [value, pow_succ]
    rcases trits (x d) with h|h|h <;> rw [h] <;>
      norm_num [show (1:F).val=1 by decide, show (2:F).val=2 by decide] <;> omega

private theorem top_cases {B u v : ℕ} {a b : F} (hu : u<B) (hv : v<B)
    (h : v+B*b.val = 2*(u+B*a.val)) :
    (a=0 ∧ b=0 ∧ v=2*u) ∨ (a=1 ∧ b=2 ∧ v=2*u) ∨
    (a=0 ∧ b=1 ∧ B+v=2*u) := by
  rcases trits a with rfl|rfl|rfl <;> rcases trits b with rfl|rfl|rfl <;>
    norm_num [show (1:F).val=1 by decide, show (2:F).val=2 by decide] at h ⊢ <;> omega

def forward {R : Type*} [CommRing R] : ℕ → (ℕ → R) → (ℕ → R) → R
  | 0, _, _ => 1
  | d+1, x, z => (1+x d-z d) * forward d x z

def two {R : Type*} [CommRing R] (a : R) := 1-(a-2)^2

def dual {R : Type*} [CommRing R] : ℕ → (ℕ → R) → (ℕ → R) → R
  | 0, _, _ => 1
  | d+1, x, z => (1-x d-z d)*dual d x z - two (z d)*forward d x z -
      two (x d)*forward d z x

private theorem dual_swap {R : Type*} [CommRing R] (d : ℕ) (x z : ℕ → R) :
    dual d x z = dual d z x := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [dual]; rw [ih]; ring

private theorem forward_ray (d : ℕ) (x z : ℕ → F) (h : value d z = 2*value d x) :
    forward d x z = if value d x = 0 then 1 else 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain h₁|h₂|h₃ := top_cases (value_lt d x) (value_lt d z) h
    · obtain ⟨a,b,e⟩ := h₁
      simp [forward, value, a, b, ih e]
    · obtain ⟨a,b,_⟩ := h₂
      simp [forward, value, a, b, show (1+1-2:F)=0 by decide]
    · obtain ⟨a,b,e⟩ := h₃
      have pos : 0 < 3^d := by positivity
      have ne : value d x ≠ 0 := by omega
      simp [forward, value, a, b, ne]

theorem dual_ray (d : ℕ) (x z : ℕ → F) (h : value d z = 2*value d x) :
    dual d x z = if value d x = 0 then 1 else 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain h₁|h₂|h₃ := top_cases (value_lt d x) (value_lt d z) h
    · obtain ⟨a,b,e⟩ := h₁
      simp [dual, value, a, b, show two (0:F)=0 by decide, ih e]
    · obtain ⟨a,b,e⟩ := h₂
      by_cases u : value d x = 0
      · simp [dual, value, a, b, show two (2:F)=1 by decide, show two (1:F)=0 by decide,
          ih e, forward_ray d x z e, u]
        decide
      · simp [dual, value, a, b, show two (2:F)=1 by decide, show two (1:F)=0 by decide,
          ih e, forward_ray d x z e, u]
    · obtain ⟨a,b,e⟩ := h₃
      have pos : 0 < 3^d := by positivity
      have ne : value d x ≠ 0 := by omega
      simp [dual, value, a, b, show two (0:F)=0 by decide, show two (1:F)=0 by decide, ne]

private theorem forward_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (x z : ℕ → R) :
    f (forward d x z) = forward d (f ∘ x) (f ∘ z) := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]

private theorem dual_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (x z : ℕ → R) :
    f (dual d x z) = dual d (f ∘ x) (f ∘ z) := by
  induction d with
  | zero => simp [dual]
  | succ d ih => simp [dual, two, ih, forward_map, map_ofNat]

section Degrees
variable {σ : Type*}
abbrev Poly (σ : Type*) := MvPolynomial σ F

private theorem linear_sub (p q : Poly σ) (hp : p.totalDegree ≤ 1)
    (hq : q.totalDegree ≤ 1) : (p-q).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le hp hq)

theorem forward_degree (d : ℕ) (x z : ℕ → Poly σ)
    (hx : ∀ i, (x i).totalDegree ≤ 1) (hz : ∀ i, (z i).totalDegree ≤ 1) :
    (forward d x z).totalDegree ≤ d := by
  induction d with
  | zero => simp [forward]
  | succ d ih =>
    have lin : (1+x d-z d).totalDegree ≤ 1 := linear_sub _ _
      ((totalDegree_add _ _).trans (max_le (by simp) (hx d))) (hz d)
    exact (totalDegree_mul _ _).trans (by omega)

theorem dual_degree (d : ℕ) (x z : ℕ → Poly σ)
    (hx : ∀ i, (x i).totalDegree ≤ 1) (hz : ∀ i, (z i).totalDegree ≤ 1) :
    (dual d x z).totalDegree ≤ d+1 := by
  induction d with
  | zero => simp [dual]
  | succ d ih =>
    have top : (1-x d-z d).totalDegree ≤ 1 :=
      linear_sub _ _ (linear_sub _ _ (by simp) (hx d)) (hz d)
    have ind (p : Poly σ) (hp : p.totalDegree ≤ 1) : (two p).totalDegree ≤ 2 := by
      have lc : (p-2).totalDegree ≤ 1 := linear_sub _ _ hp (by
        change (C (2:F) : Poly σ).totalDegree ≤ 1
        simp)
      exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans (by omega)))
    have a := totalDegree_mul (1-x d-z d) (dual d x z)
    have b := totalDegree_mul (two (z d)) (forward d x z)
    have c := totalDegree_mul (two (x d)) (forward d z x)
    have i₁ := ind _ (hz d)
    have i₂ := ind _ (hx d)
    have f₁ := forward_degree d x z hx hz
    have f₂ := forward_degree d z x hz hx
    exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le (by omega) (by omega))) (by omega))
end Degrees

abbrev Digits (d : ℕ) := Bool × Fin d

def word {d : ℕ} (v : Digits d → F) (s : Bool) (i : ℕ) : F :=
  if h : i < d then v (s, ⟨i,h⟩) else 0

def number {d : ℕ} (v : Digits d → F) (s : Bool) := value d (word v s)

private theorem value_zero_iff (d : ℕ) (x : ℕ → F) :
    value d x = 0 ↔ ∀ i < d, x i = 0 := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    have digit : (x d).val = 0 ↔ x d = 0 := ⟨fun h => by
      rcases trits (x d) with e|e|e <;> simp_all [show (1:F).val=1 by decide,
        show (2:F).val=2 by decide], fun h => by simp [h]⟩
    rw [value, Nat.add_eq_zero_iff, Nat.mul_eq_zero, or_iff_right (by positivity : 3^d ≠ 0),
      digit, ih]
    constructor
    · rintro ⟨lo, hi⟩ i h
      obtain ei|lt := eq_or_lt_of_le (Nat.le_of_lt_succ h)
      · simpa [ei] using hi
      · exact lo i lt
    · intro all
      exact ⟨fun i hi => all i (by omega), all d (by omega)⟩

private theorem zero_word {d : ℕ} (s : Bool) : number (0 : Digits d → F) s = 0 := by
  apply (value_zero_iff _ _).2
  simp [word]

private theorem zero_of_numbers {d : ℕ} {v : Digits d → F}
    (hx : number v false = 0) (hz : number v true = 0) : v = 0 := by
  funext ⟨s,i⟩
  cases s
  · simpa [word, i.isLt] using (value_zero_iff _ _).1 hx i i.isLt
  · simpa [word, i.isLt] using (value_zero_iff _ _).1 hz i i.isLt

private noncomputable def coord (d : ℕ) (s : Bool) (i : ℕ) : Poly (Digits d) :=
  if h : i < d then X (s, ⟨i,h⟩) else 0

private theorem coord_degree (d : ℕ) (s : Bool) (i : ℕ) :
    (coord d s i).totalDegree ≤ 1 := by
  unfold coord
  split <;> simp

private theorem eval_coord {d : ℕ} (v : Digits d → F) (s : Bool) :
    (eval v) ∘ coord d s = word v s := by
  funext i
  by_cases h : i < d <;> simp [coord, word, h]

/-- A polynomial nonzero at the origin and supported on the two ordinary
integer doubling rays requires total degree at least `3*d-1`. -/
theorem boundary_degree {d : ℕ} (p : Poly (Digits d))
    (hp : eval 0 p ≠ 0)
    (hs : ∀ v : Digits d → F, eval v p ≠ 0 →
      number v true = 2 * number v false ∨ number v false = 2 * number v true) :
    3*d ≤ p.totalDegree + 1 := by
  classical
  let q := dual d (coord d false) (coord d true)
  have qeval (v : Digits d → F) : eval v q = dual d (word v false) (word v true) := by
    rw [show q = _ from rfl, dual_map, eval_coord, eval_coord]
  have q0 : eval 0 q = 1 := by
    rw [qeval, dual_ray]
    · exact if_pos (zero_word false)
    · change number (0 : Digits d → F) true = 2 * number 0 false
      simp only [zero_word, mul_zero]
  have prod_eval (v : Digits d → F) :
      eval v (p*q) = if v=0 then eval 0 p else 0 := by
    by_cases h : v=0
    · subst v
      simp only [map_mul, q0, mul_one, if_true]
    simp only [map_mul, if_neg h]
    by_cases e : eval v p = 0
    · simp [e]
    apply mul_eq_zero.mpr
    right
    rw [qeval]
    rcases hs v e with fwd|rev
    · rw [dual_ray _ _ _ fwd, if_neg]
      intro hzero
      exact h (zero_of_numbers hzero (by simpa [show number v false = 0 from hzero] using fwd))
    · rw [dual_swap, dual_ray _ _ _ rev, if_neg]
      intro hzero
      exact h (zero_of_numbers (by simpa [show number v true = 0 from hzero] using rev) hzero)
  by_contra! low
  have bound := dual_degree d (coord d false) (coord d true) (coord_degree d false) (coord_degree d true)
  have prod_bound := totalDegree_mul p q
  change q.totalDegree ≤ d+1 at bound
  have small : (p*q).totalDegree < (Fintype.card F - 1) * Fintype.card (Digits d) := by
    simp [Digits, F, ZMod.card]
    omega
  have bad := (p*q).sum_eval_eq_zero small
  simp_rw [prod_eval] at bad
  exact hp (by simpa using bad)

/-- Substitution of degree-at-most-one polynomials cannot raise total degree. -/
private theorem substitute_degree {σ τ : Type*} (f : σ → Poly τ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : Poly σ) :
    (eval₂Hom C f p).totalDegree ≤ p.totalDegree := by
  classical
  calc
    _ = (∑ e ∈ p.support, eval₂Hom C f (monomial e (coeff e p))).totalDegree := by
      conv_lhs => rw [p.as_sum, map_sum]
    _ ≤ _ := totalDegree_finsetSum _ _
    _ ≤ p.totalDegree := Finset.sup_le fun e he => by
      rw [eval₂Hom_monomial]
      refine (totalDegree_mul _ _).trans ?_
      simp only [totalDegree_C, zero_add]
      apply le_trans (totalDegree_finsetProd _ _)
      apply le_trans _ (le_totalDegree he)
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e i) (hf i))

abbrev TripleDigits (d : ℕ) := Sum (Digits d) (Fin d)

def middle {d : ℕ} (v : TripleDigits d → F) :=
  value d (fun i => if h : i < d then v (.inr ⟨i,h⟩) else 0)

/-- Genuine ordinary arithmetic progression, allowing any of the three entries as middle. -/
def progression {d : ℕ} (v : TripleDigits d → F) : Prop :=
  let x := number (v ∘ Sum.inl) false
  let z := number (v ∘ Sum.inl) true
  let y := middle v
  x + z = 2*y ∨ x+y = 2*z ∨ y+z = 2*x

/-- Every polynomial supported on genuine unordered integer progressions
and nonzero at the origin has degree at least `3*d-1`. -/
theorem integer_progression_degree {d : ℕ} (p : Poly (TripleDigits d))
    (hp : eval 0 p ≠ 0) (hs : ∀ v, eval v p ≠ 0 → progression v) :
    3*d ≤ p.totalDegree+1 := by
  classical
  let f : TripleDigits d → Poly (Digits d) := Sum.elim X (fun _ => 0)
  let r := eval₂Hom C f p
  have compare (v : Digits d → F) :
      eval v r = eval (Sum.elim v (fun _ : Fin d => 0)) p := by
    have eqn : (eval v).comp (eval₂Hom C f) = eval (Sum.elim v (fun _ : Fin d => 0)) := by
      ext i
      · simp
      · cases i <;> simp [f]
    exact RingHom.congr_fun eqn p
  have at_zero : eval 0 r ≠ 0 := by
    rw [compare]
    convert hp using 3
    funext i
    cases i <;> rfl
  have rays (v : Digits d → F) (h : eval v r ≠ 0) :
      number v true = 2 * number v false ∨ number v false = 2 * number v true := by
    rw [compare] at h
    have eqn := hs _ h
    have my : middle (Sum.elim v (fun _ : Fin d => (0:F))) = 0 := by
      apply (value_zero_iff _ _).2
      simp
    simp [progression, my, Function.comp_def] at eqn
    rcases eqn with ⟨hx,hz⟩|h₁|h₂
    · exact Or.inl (by simp [hx,hz])
    · exact Or.inr h₁
    · exact Or.inl h₂
  have degree := substitute_degree f (fun i => by cases i <;> simp [f]) p
  exact (boundary_degree r at_zero rays).trans (Nat.add_le_add_right degree 1)

#print axioms dual_ray
#print axioms boundary_degree
#print axioms integer_progression_degree

end DoublingRay
