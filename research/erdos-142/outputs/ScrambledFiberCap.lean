import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Independent translations of cyclic fibres in an integer block construction. -/

namespace ScrambledFiberCap

/-- A modular midpoint row in the representatives from zero through N-1
has integer residual zero, N, or -N. -/
theorem representative_carries {N x y z : ℤ} (hN : 0 < N)
    (hx : 0 ≤ x ∧ x < N) (hy : 0 ≤ y ∧ y < N) (hz : 0 ≤ z ∧ z < N)
    (h : N ∣ x+z-2*y) :
    x+z-2*y = 0 ∨ x+z-2*y = N ∨ x+z-2*y = -N := by
  obtain ⟨k,hk⟩ := h
  have lo : -2 < k := by
    by_contra! he
    have := mul_le_mul_of_nonneg_left he hN.le
    omega
  have hi : k < 2 := by
    by_contra! he
    have := mul_le_mul_of_nonneg_left he hN.le
    omega
  interval_cases k <;> simp_all

private theorem floor_cell {M N Q t : ℤ} (hM : 0 < M)
    (lo : M*Q ≤ N) (hi : N < M*(Q+1)) (ht : M*t = N) : t=Q := by
  by_contra h
  rcases lt_or_gt_of_ne h with lt | gt
  · have strict := mul_lt_mul_of_pos_left lt hM
    omega
  · have ge : Q+1 ≤ t := by omega
    have := mul_le_mul_of_nonneg_left ge hM.le
    omega

/-- After the tags agree, a wrap can occur only at an exact block boundary.
In either case the fibre residual vanishes modulo Q. -/
theorem equal_tag_fibre_row {M N Q t : ℤ} (hM : 0 < M)
    (lo : M*Q ≤ N) (hi : N < M*(Q+1))
    (carry : M*t=0 ∨ M*t=N ∨ M*t= -N) : Q ∣ t := by
  rcases carry with he | he | he
  · have ht : t=0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hM)
    simp [ht]
  · have ht := floor_cell hM lo hi he
    simp [ht]
  · have hm : M*(-t)=N := by rw [mul_neg,he]; omega
    have ht := floor_cell hM lo hi hm
    exact ⟨-1, by omega⟩

/-- Tag residues with midpoint residual 0 or either wrap residue must coincide. -/
def TagsSeparated (M N : ℕ) (S : Set ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
    ((M : ℤ) ∣ i+k-2*j ∨ (M : ℤ) ∣ i+k-2*j-N ∨ (M : ℤ) ∣ i+k-2*j+N) →
    i=j ∧ k=j

/-- Select the representatives i+M*a with tag i and fibre coordinate a in
the translate of T by shift i on the cycle of length Q. -/
def assembled (N M Q : ℕ) (S : Set ℤ) (T : Set (ZMod Q))
    (shift : ℤ → ZMod Q) : Set (ZMod N) :=
  {v | ∃ i ∈ S, ∃ a : ℤ, (0 ≤ a ∧ a < Q) ∧
    (a : ZMod Q) - shift i ∈ T ∧ v = ((i+(M : ℤ)*a : ℤ) : ZMod N)}

private theorem representative_bounds {N M Q : ℕ} {i a : ℤ}
    (mpos : 0 < M) (hlo : M*Q ≤ N)
    (hi : 0 ≤ i ∧ i < M) (ha : 0 ≤ a ∧ a < Q) :
    0 ≤ i+(M : ℤ)*a ∧ i+(M : ℤ)*a < N := by
  have mpos' : (0 : ℤ) < M := by exact_mod_cast mpos
  have hlo' : (M : ℤ)*Q ≤ N := by exact_mod_cast hlo
  have hl : 0 ≤ (M : ℤ)*a := mul_nonneg mpos'.le ha.1
  have le : a+1 ≤ (Q : ℤ) := by omega
  have hu := mul_le_mul_of_nonneg_left le mpos'.le
  rw [mul_add,mul_one] at hu
  omega

/-- For every modulus, when Q is the integer quotient of N by M, separated
tags and independently translated progression-free cyclic fibres give an
actual progression-free subset of ZMod N. -/
theorem assembled_threeAPFree {N M Q : ℕ} (npositive : 0<N) (mpositive : 0<M)
    (lo : M*Q ≤ N) (hi : N < M*(Q+1)) {S : Set ℤ} {T : Set (ZMod Q)}
    (tagsRange : ∀ i ∈ S, 0 ≤ i ∧ i < M) (tags : TagsSeparated M N S)
    (free : ThreeAPFree T) (shift : ℤ → ZMod Q) :
    ThreeAPFree (assembled N M Q S T shift) := by
  intro x hx y hy z hz hrow
  obtain ⟨i,hiS,a,ha,haT,rfl⟩ := hx
  obtain ⟨j,hjS,b,hb,hbT,rfl⟩ := hy
  obtain ⟨k,hkS,c,hc,hcT,rfl⟩ := hz
  have zero :
      (((i+(M : ℤ)*a)+(k+M*c)-2*(j+M*b) : ℤ) : ZMod N)=0 := by
    push_cast
    push_cast at hrow
    linear_combination hrow
  have modular := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp zero
  have carries := representative_carries (by exact_mod_cast npositive)
    (representative_bounds mpositive lo (tagsRange i hiS) ha)
    (representative_bounds mpositive lo (tagsRange j hjS) hb)
    (representative_bounds mpositive lo (tagsRange k hkS) hc) modular
  have split : (i+(M : ℤ)*a)+(k+M*c)-2*(j+M*b) =
      i+k-2*j+(M : ℤ)*(a+c-2*b) := by ring
  rw [split] at carries
  have tagsRow : ((M : ℤ) ∣ i+k-2*j ∨ (M : ℤ) ∣ i+k-2*j-N ∨
      (M : ℤ) ∣ i+k-2*j+N) := by
    rcases carries with eqn | eqn | eqn
    · exact Or.inl ⟨-(a+c-2*b), by rw [mul_neg]; omega⟩
    · exact Or.inr (Or.inl ⟨-(a+c-2*b), by rw [mul_neg]; omega⟩)
    · exact Or.inr (Or.inr ⟨-(a+c-2*b), by rw [mul_neg]; omega⟩)
  obtain ⟨ij,kj⟩ := tags i hiS j hjS k hkS tagsRow
  subst i
  subst k
  have trivialTag : j+j-2*j=0 := by ring
  rw [trivialTag,zero_add] at carries
  have hi' : (N : ℤ) < (M : ℤ)*((Q : ℤ)+1) := by exact_mod_cast hi
  have fibre := equal_tag_fibre_row (by exact_mod_cast mpositive)
    (by exact_mod_cast lo) hi' carries
  have zrow := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr fibre
  push_cast at zrow
  have translated : ((a : ZMod Q)-shift j)+((c : ZMod Q)-shift j) =
      ((b : ZMod Q)-shift j)+((b : ZMod Q)-shift j) := by linear_combination zrow
  have ab : (a : ZMod Q) = (b : ZMod Q) := by
    simpa using sub_left_inj.mp (free haT hbT hcT translated)
  have rem := (ZMod.intCast_eq_intCast_iff' a b Q).mp ab
  rw [Int.emod_eq_of_lt ha.1 ha.2,Int.emod_eq_of_lt hb.1 hb.2] at rem
  rw [rem]

#print axioms representative_carries
#print axioms equal_tag_fibre_row
#print axioms assembled_threeAPFree

end ScrambledFiberCap
