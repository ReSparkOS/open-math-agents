import EKLFourDigitRows

/-! EKL, Definition 2.1 and Conjecture 2.4 (arXiv:2211.02588).
A word belongs to S(D,n) if each digit of D occurs n/|D| times. When |D| divides n
this alone forces every coordinate to lie in D. -/

namespace EKLFourDigitWords
open EKLFourDigitRows

def alphabet (t : ℕ) : Finset ℕ := insert (2*t+2) (Finset.range (2*t+1))

theorem card_alphabet (t : ℕ) : (alphabet t).card = 2*t+2 := by
  have hn : 2*t+2 ∉ Finset.range (2*t+1) := by simp
  simp [alphabet, hn]

def multiplicity {m n : ℕ} (x : Fin n → ZMod m) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (x i).val = a).card

def frequencyClass {m : ℕ} (D : Finset ℕ) (n : ℕ) : Set (Fin n → ZMod m) :=
  {x | ∀ a ∈ D, multiplicity x a = n/D.card}

theorem supported {m n : ℕ} {D : Finset ℕ} (hd : D.card ∣ n)
    {x : Fin n → ZMod m} (hx : x ∈ frequencyClass D n) (i : Fin n) :
    (x i).val ∈ D := by
  let used := Finset.univ.filter (fun j : Fin n => (x j).val ∈ D)
  have count : used.card = n := calc
    _ = ∑ a ∈ D, multiplicity x a :=
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ D (fun j => (x j).val)).symm
    _ = D.card * (n / D.card) := Finset.sum_const_nat hx
    _ = n := Nat.mul_div_cancel' hd
  have all : used = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset ..) (by simp [count])
  exact (Finset.mem_filter.mp (show i ∈ used by rw [all]; exact Finset.mem_univ _)).2

theorem height_by_multiplicities {m n : ℕ} {D : Finset ℕ} {t : ℤ}
    {x : Fin n → ZMod m} (hs : ∀ i, (x i).val ∈ D) :
    wordHeight t x = ∑ a ∈ D, (multiplicity x a : ℤ) * height t a := by
  have split := Finset.sum_fiberwise_of_maps_to' (s := Finset.univ)
    (g := fun i => (x i).val) (fun i _ => hs i) (fun a => height t a)
  simpa [wordHeight, multiplicity, nsmul_eq_mul] using split.symm

/-- Every common digit histogram, balanced or otherwise, excludes a nonzero four-step row. -/
theorem fixed_type_free {m n t : ℕ} [NeZero m] (ht : 3 ≤ t) (hm : m = 4*t+1)
    {x y z w d : Fin n → ZMod m} (supportedX : ∀ i, (x i).val ∈ alphabet t)
    (supportedY : ∀ i, (y i).val ∈ alphabet t) (supportedZ : ∀ i, (z i).val ∈ alphabet t)
    (supportedW : ∀ i, (w i).val ∈ alphabet t)
    (hxy : x+d=y) (hyz : y+d=z) (hzw : z+d=w)
    (freqXY : ∀ a ∈ alphabet t, multiplicity x a = multiplicity y a)
    (freqZW : ∀ a ∈ alphabet t, multiplicity z a = multiplicity w a) : d=0 := by
  have hd {a : ℕ} (ha : a ∈ alphabet t) : digit (t:ℤ) a := by
    simp only [alphabet, Finset.mem_insert, Finset.mem_range] at ha
    unfold digit
    omega
  apply common_level_free (by exact_mod_cast ht) (by exact_mod_cast hm)
    (fun i => hd (supportedX i)) (fun i => hd (supportedY i))
    (fun i => hd (supportedZ i)) (fun i => hd (supportedW i)) hxy hyz hzw
  · rw [height_by_multiplicities supportedX, height_by_multiplicities supportedY]
    exact Finset.sum_congr rfl (fun a ha => by rw [freqXY a ha])
  · rw [height_by_multiplicities supportedZ, height_by_multiplicities supportedW]
    exact Finset.sum_congr rfl (fun a ha => by rw [freqZW a ha])

/-- The precise balanced type in EKL Conjecture 2.4. -/
theorem conjecture_2_4 {p n : ℕ} (prime : p.Prime) (hp : 13 ≤ p) (modulus : p % 4 = 1)
    (length : (p+3)/2 ∣ n) {x y z w d : Fin n → ZMod p}
    (hx : x ∈ frequencyClass (insert ((p+3)/2) (Finset.range ((p-1)/2+1))) n)
    (hy : y ∈ frequencyClass (insert ((p+3)/2) (Finset.range ((p-1)/2+1))) n)
    (hz : z ∈ frequencyClass (insert ((p+3)/2) (Finset.range ((p-1)/2+1))) n)
    (hw : w ∈ frequencyClass (insert ((p+3)/2) (Finset.range ((p-1)/2+1))) n)
    (hxy : x+d=y) (hyz : y+d=z) (hzw : z+d=w) : d=0 := by
  have : NeZero p := ⟨prime.ne_zero⟩
  let t := p/4
  have ht : 3 ≤ t := by dsimp [t]; omega
  have hm : p = 4*t+1 := by dsimp [t]; omega
  have hD : insert ((p+3)/2) (Finset.range ((p-1)/2+1)) = alphabet t := by
    have h₁ : (p+3)/2 = 2*t+2 := by omega
    have h₂ : (p-1)/2+1 = 2*t+1 := by omega
    rw [h₁,h₂]
    rfl
  rw [hD] at hx hy hz hw
  have hdiv : (alphabet t).card ∣ n := by
    rw [card_alphabet, show 2*t+2 = (p+3)/2 by omega]
    exact length
  exact fixed_type_free ht hm (supported hdiv hx) (supported hdiv hy) (supported hdiv hz)
    (supported hdiv hw) hxy hyz hzw (fun a ha => (hx a ha).trans (hy a ha).symm)
    (fun a ha => (hz a ha).trans (hw a ha).symm)

#print axioms supported
#print axioms height_by_multiplicities
#print axioms fixed_type_free
#print axioms conjecture_2_4
end EKLFourDigitWords
