import Mathlib.Tactic
import Mathlib.Data.Finset.Prod

/-!
# A base-19 special case of a subproblem of Erdős #142

Take any nonempty subset of the positive integers obtained by adding one to a
length-`d` base-19 string with digits in `{0,1,2,4,5,7,8,9}`. The theorem
`base19_special_case` extracts a subset containing no nonconstant midpoint
triple and proves its size bound. The theorem `base19_chart` supplies the
one-color, zero-exception chart with constant three in the project's notation.

The finite covers are explicit witnesses. Lean checks their midpoint triples
and weighted coverage. Double counting selects a row without randomness.
Pairing successive digits works because adding two allowed digits produces
at most 18, so no carry crosses a base-19 digit boundary.
-/

namespace Base19

abbrev Row := ℕ × List ℕ

def weighted (rs : List Row) (f : List ℕ → ℕ) : ℕ :=
  (rs.map fun r => r.1 * f r.2).sum

def mass (rs : List Row) := weighted rs (fun _ => 1)

def atPoint (rs : List Row) (x : ℕ) := weighted rs (fun r => if x ∈ r then 1 else 0)

private theorem weighted_cons (r : Row) (rs : List Row) (f : List ℕ → ℕ) :
    weighted (r :: rs) f = r.1 * f r.2 + weighted rs f := by simp [weighted]

private theorem weighted_mono {rs : List Row} {f g : List ℕ → ℕ}
    (h : ∀ r ∈ rs, f r.2 ≤ g r.2) : weighted rs f ≤ weighted rs g := by
  induction rs with
  | nil => simp [weighted]
  | cons r rs ih =>
    simp only [weighted, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h r (by simp)))
      (ih (fun q hq => h q (by simp [hq])))

private theorem weighted_affine (rs : List Row) (f : List ℕ → ℕ) (a b : ℕ) :
    weighted rs (fun v => a * f v + b) = a * weighted rs f + b * mass rs := by
  induction rs with
  | nil => simp [weighted, mass]
  | cons r rs ih =>
    simp only [mass, weighted_cons] at ih ⊢
    rw [ih]
    ring

private theorem double_count (rs : List Row) (A : Finset ℕ) (f : ℕ → ℕ) :
    weighted rs (fun row => (A.filter (fun x => f x ∈ row)).card) =
      ∑ x ∈ A, atPoint rs (f x) := by
  induction rs with
  | nil => simp [weighted, atPoint]
  | cons r rs ih =>
    simp only [atPoint, weighted_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih, ← Finset.mul_sum]
    simp

private theorem choose_row (rs : List Row) (A : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ)
    (hm : 0 < mass rs) (h : ∀ x ∈ A, a * mass rs ≤ b * atPoint rs (f x)) :
    ∃ r ∈ rs, a * A.card ≤ b * (A.filter (fun x => f x ∈ r.2)).card := by
  classical
  by_contra! hn
  let counts := fun row : List ℕ => (A.filter (fun x => f x ∈ row)).card
  have hgap : weighted rs (fun row => b * counts row + 1) ≤
      weighted rs (fun _ => 0 * 1 + a * A.card) :=
    weighted_mono (fun r hr => by simpa [counts] using Nat.succ_le_of_lt (hn r hr))
  rw [weighted_affine, weighted_affine] at hgap
  simp only [one_mul, zero_mul, zero_add] at hgap
  have hs := Finset.sum_le_sum h
  rw [← Finset.mul_sum A _ b, ← double_count] at hs
  simp only [Finset.sum_const, smul_eq_mul] at hs
  dsimp [counts] at hgap
  have he : A.card * (a * mass rs) = a * A.card * mass rs := by ring
  omega

def apCheck (row : List ℕ) : Bool :=
  row.all fun x => row.all fun y =>
    decide (x = y) || decide (2*y < x) || !(row.contains (2*y-x))

private theorem row_rigid {row : List ℕ} (h : apCheck row = true)
    {x y z : ℕ} (hx : x ∈ row) (hy : y ∈ row) (hz : z ∈ row)
    (eqn : x + z = 2*y) : x = y := by
  have h1 := List.all_eq_true.mp h x hx
  have h2 := List.all_eq_true.mp h1 y hy
  by_contra hne
  have hge : ¬ 2*y < x := by omega
  have hsub : 2*y-x = z := by omega
  simp [hne, hge, hsub, hz] at h2

def digits : List ℕ := [0,1,2,4,5,7,8,9]
def pairs : List ℕ := digits.flatMap fun x => digits.map fun y => 19*x+y

-- ROWS

-- CERTIFICATE

/-- All unshifted digit strings, grouped into pairs starting at the units digit. -/
def words : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => digits.toFinset
  | d+2 => ((words d) ×ˢ pairs.toFinset).image (fun p => 361*p.1+p.2)

def numerator : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | d+2 => 8 * numerator d

def denominator : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | d+2 => 19 * denominator d

private theorem pair_bound {v : ℕ} (h : v ∈ pairs) : v ≤ 180 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show pairs.all (fun x => decide (x ≤ 180)) = true by decide) v h)

private theorem split_word {d v : ℕ} (h : v ∈ words (d+2)) :
    v / 361 ∈ words d ∧ v % 361 ∈ pairs := by
  obtain ⟨⟨u,l⟩, hm, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hu, hl⟩ := Finset.mem_product.mp hm
  have hl' : l ∈ pairs := List.mem_toFinset.mp hl
  have small := pair_bound hl'
  have e1 : (361*u+l)/361 = u := by omega
  have e2 : (361*u+l)%361 = l := by omega
  change (361*u+l)/361 ∈ words d ∧ (361*u+l)%361 ∈ pairs
  simpa only [e1, e2] using And.intro hu hl'

private theorem words_card : ∀ d, (words d).card ≤ 8^d
  | 0 => by simp [words]
  | 1 => by decide
  | d+2 => by
    have hp : pairs.toFinset.card = 64 := by decide
    calc
      (words (d+2)).card ≤ ((words d) ×ˢ pairs.toFinset).card := Finset.card_image_le
      _ = (words d).card * 64 := by rw [Finset.card_product, hp]
      _ ≤ 8^d * 64 := Nat.mul_le_mul_right _ (words_card d)
      _ = 8^(d+2) := by ring

private theorem select_block (rows : List Row) (values : List ℕ)
    (a b : ℕ) (positive : 0 < mass rows)
    (covered : values.all (fun x => decide (a*mass rows ≤ b*atPoint rows x)) = true)
    (rigid : rows.all (fun r => apCheck r.2) = true)
    (A : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ A, f x ∈ values) :
    ∃ B ⊆ A, a*A.card ≤ b*B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, f x + f z = 2*f y → f x = f y := by
  obtain ⟨r,hr,hsize⟩ := choose_row rows A f a b positive
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp covered _ (hf x hx)))
  refine ⟨A.filter (fun x => f x ∈ r.2), Finset.filter_subset _ _, hsize, ?_⟩
  intro x hx y hy z hz he
  exact row_rigid (List.all_eq_true.mp rigid _ hr)
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 he

private theorem extract : ∀ (d : ℕ) (A : Finset ℕ) (f : ℕ → ℕ),
    (∀ x ∈ A, f x ∈ words d) →
    ∃ B ⊆ A, numerator d * A.card ≤ denominator d * B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, f x + f z = 2*f y → f x = f y
  | 0, A, f, hf => by
    refine ⟨A, Finset.Subset.rfl, by simp [numerator, denominator], ?_⟩
    intro x hx y hy z hz he
    have ex : f x = 0 := by simpa [words] using hf x hx
    have ey : f y = 0 := by simpa [words] using hf y hy
    exact ex.trans ey.symm
  | 1, A, f, hf => select_block one digits 4 7 one_mass one_covers one_rigid A f
      (fun x hx => List.mem_toFinset.mp (hf x hx))
  | d+2, A, f, hf => by
    obtain ⟨D,hDA,hD,low⟩ := select_block two pairs 8 19 two_mass two_covers two_rigid A
      (fun x => f x % 361) (fun x hx => (split_word (hf x hx)).2)
    obtain ⟨B,hBD,hB,high⟩ := extract d D (fun x => f x / 361)
      (fun x hx => (split_word (hf x (hDA hx))).1)
    refine ⟨B, hBD.trans hDA, ?_, ?_⟩
    · change (8*numerator d)*A.card ≤ (19*denominator d)*B.card
      calc
        _ = numerator d * (8*A.card) := by ring
        _ ≤ numerator d * (19*D.card) := Nat.mul_le_mul_left _ hD
        _ = 19 * (numerator d * D.card) := by ring
        _ ≤ 19 * (denominator d * B.card) := Nat.mul_le_mul_left _ hB
        _ = _ := by ring
    · intro x hx y hy z hz he
      have small (v) (hv : v ∈ B) := pair_bound (split_word (hf v (hDA (hBD hv)))).2
      have sx := small x hx
      have sy := small y hy
      have sz := small z hz
      have hlow : f x % 361 + f z % 361 = 2*(f y % 361) := by omega
      have hhigh : f x / 361 + f z / 361 = 2*(f y / 361) := by omega
      have el := low x (hBD hx) y (hBD hy) z (hBD hz) hlow
      have eh := high x hx y hy z hz hhigh
      omega

private theorem num_pos : ∀ d, 0 < numerator d
  | 0 => by decide
  | 1 => by decide
  | d+2 => Nat.mul_pos (by decide) (num_pos d)

private theorem scale : ∀ d, 2*8^d*(denominator d)^2 ≤ 3*19^d*(numerator d)^2
  | 0 => by decide
  | 1 => by decide
  | d+2 => by
    change 2*8^(d+2)*(19*denominator d)^2 ≤ 3*19^(d+2)*(8*numerator d)^2
    calc
      _ = 23104 * (2*8^d*(denominator d)^2) := by ring
      _ ≤ 23104 * (3*19^d*(numerator d)^2) := Nat.mul_le_mul_left _ (scale d)
      _ = _ := by ring

/-- The base-19 special case, for arbitrary subsets in every dimension. -/
theorem base19_special_case (d : ℕ) (A : Finset ℕ)
    (hA : A ⊆ (words d).image (fun x => x+1)) (hne : A.Nonempty) :
    ∃ B ⊆ A, B.Nonempty ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=2*y → x=y) ∧
      A.card^3 ≤ 3*((19^d+1)/2)*B.card^2 := by
  let N := (19^d+1)/2
  have posx (x) (hx : x ∈ A) : 0 < x ∧ x-1 ∈ words d := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hA hx)
    simpa using And.intro (Nat.zero_lt_succ v) hv
  obtain ⟨B,hBA,hsize,hfree⟩ := extract d A (fun x => x-1) (fun x hx => (posx x hx).2)
  have hp := num_pos d
  have hp2 := Nat.pow_pos hp (n := 2)
  have hApos := Finset.card_pos.mpr hne
  have hbne : B.Nonempty := by
    by_contra! h
    have hzero : B.card = 0 := by simp [h]
    rw [hzero, Nat.mul_zero] at hsize
    exact (Nat.not_lt_of_ge hsize) (Nat.mul_pos hp hApos)
  refine ⟨B,hBA,hbne,?_,?_⟩
  · intro x hx y hy z hz he
    have ex := (posx x (hBA hx)).1
    have ey := (posx y (hBA hy)).1
    have ez := (posx z (hBA hz)).1
    have eqn := hfree x hx y hy z hz (by omega)
    omega
  · have hac : A.card ≤ 8^d :=
      (Finset.card_le_card hA).trans (Finset.card_image_le.trans (words_card d))
    have hN : 19^d ≤ 2*N := by dsimp [N]; omega
    have hbound : 2*(A.card*(denominator d)^2) ≤ 2*(3*N*(numerator d)^2) := by
      calc
        _ = (2*A.card)*(denominator d)^2 := by ring
        _ ≤ (2*8^d)*(denominator d)^2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hac)
        _ ≤ 3*19^d*(numerator d)^2 := scale d
        _ ≤ 3*(2*N)*(numerator d)^2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
        _ = _ := by ring
    have hbound' : A.card*(denominator d)^2 ≤ 3*N*(numerator d)^2 := by omega
    have hsquare := Nat.pow_le_pow_left hsize 2
    have result : A.card^3*(numerator d)^2 ≤ (3*N*B.card^2)*(numerator d)^2 := by
      calc
        _ = A.card*(numerator d*A.card)^2 := by ring
        _ ≤ A.card*(denominator d*B.card)^2 := Nat.mul_le_mul_left _ hsquare
        _ = (A.card*(denominator d)^2)*B.card^2 := by ring
        _ ≤ (3*N*(numerator d)^2)*B.card^2 := Nat.mul_le_mul_right _ hbound'
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right result hp2

/-- The project's chart conclusion restricted to the digit family above. -/
theorem base19_chart (d : ℕ) (A : Finset ℕ)
    (hA : A ⊆ (words d).image (fun x => x+1)) (hne : A.Nonempty) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
        c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t) ∈ E) ∧
      A.card^3*q^2*(B.card+E.card) ≤ 3*((19^d+1)/2)*B.card^3 := by
  obtain ⟨B, hBA, hB, hf, hc⟩ := base19_special_case d A hA hne
  refine ⟨B, hBA, hB, 1, fun _ => 0, ∅, ?_, ?_⟩
  · intro a t ht h1 h2 h3 _ _
    have eqn := hf a h1 (a+t) h2 (a+2*t) h3 (by omega)
    omega
  · simp only [one_pow, mul_one, Finset.card_empty, add_zero]
    calc
      _ ≤ (3*((19^d+1)/2)*B.card^2)*B.card := Nat.mul_le_mul_right _ hc
      _ = _ := by ring

#print axioms base19_special_case
#print axioms base19_chart

end Base19
