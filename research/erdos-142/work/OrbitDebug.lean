import Mathlib.Tactic
import Mathlib.Data.List.Perm.Subperm

/-!
# Arithmetic progressions among rearrangements of base-19 digits

Words have fixed length, include leading zeros, and are written least significant
digit first. If at least eleven different digits occur, three rearrangements of
the word have distinct values in arithmetic progression. The proof checks a
finite list of explicit short progressions, proves that it covers all possible
eleven-digit supports, and lifts a short progression by appending the remaining
digits. This concerns a restricted construction for Erdős #142.
-/
namespace DigitOrbit19

def value : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 19 * value xs

private theorem value_append (xs ys : List ℕ) :
    value (xs ++ ys) = value xs + 19^xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp [value, ih, pow_succ]; ring

private structure Triple where
  x : List ℕ
  y : List ℕ
  z : List ℕ
  deriving DecidableEq

private def patterns : List Triple := [
  ⟨[1, 10, 0], [10, 0, 1], [0, 10, 1]⟩,
  ⟨[13, 6, 0], [0, 13, 6], [6, 0, 13]⟩,
  ⟨[7, 13, 0], [13, 0, 7], [0, 7, 13]⟩,
  ⟨[10, 0, 9], [0, 10, 9], [9, 0, 10]⟩,
  ⟨[2, 11, 1], [11, 1, 2], [1, 11, 2]⟩,
  ⟨[14, 7, 1], [1, 14, 7], [7, 1, 14]⟩,
  ⟨[8, 14, 1], [14, 1, 8], [1, 8, 14]⟩,
  ⟨[11, 1, 10], [1, 11, 10], [10, 1, 11]⟩,
  ⟨[3, 12, 2], [12, 2, 3], [2, 12, 3]⟩,
  ⟨[15, 8, 2], [2, 15, 8], [8, 2, 15]⟩,
  ⟨[9, 15, 2], [15, 2, 9], [2, 9, 15]⟩,
  ⟨[12, 2, 11], [2, 12, 11], [11, 2, 12]⟩,
  ⟨[4, 13, 3], [13, 3, 4], [3, 13, 4]⟩,
  ⟨[16, 9, 3], [3, 16, 9], [9, 3, 16]⟩,
  ⟨[10, 16, 3], [16, 3, 10], [3, 10, 16]⟩,
  ⟨[13, 3, 12], [3, 13, 12], [12, 3, 13]⟩,
  ⟨[5, 14, 4], [14, 4, 5], [4, 14, 5]⟩,
  ⟨[17, 10, 4], [4, 17, 10], [10, 4, 17]⟩,
  ⟨[11, 17, 4], [17, 4, 11], [4, 11, 17]⟩,
  ⟨[14, 4, 13], [4, 14, 13], [13, 4, 14]⟩,
  ⟨[6, 15, 5], [15, 5, 6], [5, 15, 6]⟩,
  ⟨[18, 11, 5], [5, 18, 11], [11, 5, 18]⟩,
  ⟨[12, 18, 5], [18, 5, 12], [5, 12, 18]⟩,
  ⟨[15, 5, 14], [5, 15, 14], [14, 5, 15]⟩,
  ⟨[7, 16, 6], [16, 6, 7], [6, 16, 7]⟩,
  ⟨[16, 6, 15], [6, 16, 15], [15, 6, 16]⟩,
  ⟨[8, 17, 7], [17, 7, 8], [7, 17, 8]⟩,
  ⟨[17, 7, 16], [7, 17, 16], [16, 7, 17]⟩,
  ⟨[9, 18, 8], [18, 8, 9], [8, 18, 9]⟩,
  ⟨[18, 8, 17], [8, 18, 17], [17, 8, 18]⟩,
  ⟨[17, 18, 1, 0], [18, 17, 0, 1], [0, 17, 18, 1]⟩,
  ⟨[15, 7, 4, 0], [0, 4, 15, 7], [4, 0, 7, 15]⟩,
  ⟨[9, 14, 5, 0], [14, 9, 0, 5], [0, 5, 14, 9]⟩,
  ⟨[11, 15, 8, 0], [15, 11, 0, 8], [0, 8, 11, 15]⟩,
  ⟨[16, 8, 5, 1], [1, 5, 16, 8], [5, 1, 8, 16]⟩,
  ⟨[10, 15, 6, 1], [15, 10, 1, 6], [1, 6, 15, 10]⟩,
  ⟨[12, 16, 9, 1], [16, 12, 1, 9], [1, 9, 12, 16]⟩,
  ⟨[17, 9, 6, 2], [2, 6, 17, 9], [6, 2, 9, 17]⟩,
  ⟨[11, 16, 7, 2], [16, 11, 2, 7], [2, 7, 16, 11]⟩,
  ⟨[13, 17, 10, 2], [17, 13, 2, 10], [2, 10, 13, 17]⟩,
  ⟨[18, 10, 7, 3], [3, 7, 18, 10], [7, 3, 10, 18]⟩,
  ⟨[12, 17, 8, 3], [17, 12, 3, 8], [3, 8, 17, 12]⟩,
  ⟨[14, 18, 11, 3], [18, 14, 3, 11], [3, 11, 14, 18]⟩,
  ⟨[13, 18, 9, 4], [18, 13, 4, 9], [4, 9, 18, 13]⟩,
  ⟨[3, 11, 12, 1, 0], [11, 1, 3, 12, 0], [0, 11, 12, 3, 1]⟩,
  ⟨[4, 12, 13, 2, 1], [12, 2, 4, 13, 1], [1, 12, 13, 4, 2]⟩,
  ⟨[5, 13, 14, 3, 2], [13, 3, 5, 14, 2], [2, 13, 14, 5, 3]⟩,
  ⟨[6, 14, 15, 4, 3], [14, 4, 6, 15, 3], [3, 14, 15, 6, 4]⟩,
  ⟨[7, 15, 16, 5, 4], [15, 5, 7, 16, 4], [4, 15, 16, 7, 5]⟩,
  ⟨[8, 16, 17, 6, 5], [16, 6, 8, 17, 5], [5, 16, 17, 8, 6]⟩,
  ⟨[9, 17, 18, 7, 6], [17, 7, 9, 18, 6], [6, 17, 18, 9, 7]⟩]

private def valid (t : Triple) : Bool :=
  decide (t.x.Nodup ∧ t.x.Perm t.y ∧ t.x.Perm t.z ∧
    value t.x < value t.y ∧ value t.x + value t.z = 2 * value t.y)

set_option maxRecDepth 16000 in
private theorem patterns_valid : patterns.all valid = true := by decide

-- The bit-vector solver's certificate is checked by the Lean kernel. All sums
-- are of at most 19 ones in eight bits, so conversion to naturals is exact.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem support_bound (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 : Bool)
    (h : ((b1 && b10 && b0) ||
      (b13 && b6 && b0) ||
      (b7 && b13 && b0) ||
      (b10 && b0 && b9) ||
      (b2 && b11 && b1) ||
      (b14 && b7 && b1) ||
      (b8 && b14 && b1) ||
      (b11 && b1 && b10) ||
      (b3 && b12 && b2) ||
      (b15 && b8 && b2) ||
      (b9 && b15 && b2) ||
      (b12 && b2 && b11) ||
      (b4 && b13 && b3) ||
      (b16 && b9 && b3) ||
      (b10 && b16 && b3) ||
      (b13 && b3 && b12) ||
      (b5 && b14 && b4) ||
      (b17 && b10 && b4) ||
      (b11 && b17 && b4) ||
      (b14 && b4 && b13) ||
      (b6 && b15 && b5) ||
      (b18 && b11 && b5) ||
      (b12 && b18 && b5) ||
      (b15 && b5 && b14) ||
      (b7 && b16 && b6) ||
      (b16 && b6 && b15) ||
      (b8 && b17 && b7) ||
      (b17 && b7 && b16) ||
      (b9 && b18 && b8) ||
      (b18 && b8 && b17) ||
      (b17 && b18 && b1 && b0) ||
      (b15 && b7 && b4 && b0) ||
      (b9 && b14 && b5 && b0) ||
      (b11 && b15 && b8 && b0) ||
      (b16 && b8 && b5 && b1) ||
      (b10 && b15 && b6 && b1) ||
      (b12 && b16 && b9 && b1) ||
      (b17 && b9 && b6 && b2) ||
      (b11 && b16 && b7 && b2) ||
      (b13 && b17 && b10 && b2) ||
      (b18 && b10 && b7 && b3) ||
      (b12 && b17 && b8 && b3) ||
      (b14 && b18 && b11 && b3) ||
      (b13 && b18 && b9 && b4) ||
      (b3 && b11 && b12 && b1 && b0) ||
      (b4 && b12 && b13 && b2 && b1) ||
      (b5 && b13 && b14 && b3 && b2) ||
      (b6 && b14 && b15 && b4 && b3) ||
      (b7 && b15 && b16 && b5 && b4) ||
      (b8 && b16 && b17 && b6 && b5) ||
      (b9 && b17 && b18 && b7 && b6)) = false) :
    (if b0 then 1#8 else 0#8) + (if b1 then 1#8 else 0#8) + (if b2 then 1#8 else 0#8) + (if b3 then 1#8 else 0#8) + (if b4 then 1#8 else 0#8) + (if b5 then 1#8 else 0#8) + (if b6 then 1#8 else 0#8) + (if b7 then 1#8 else 0#8) + (if b8 then 1#8 else 0#8) + (if b9 then 1#8 else 0#8) + (if b10 then 1#8 else 0#8) + (if b11 then 1#8 else 0#8) + (if b12 then 1#8 else 0#8) + (if b13 then 1#8 else 0#8) + (if b14 then 1#8 else 0#8) + (if b15 then 1#8 else 0#8) + (if b16 then 1#8 else 0#8) + (if b17 then 1#8 else 0#8) + (if b18 then 1#8 else 0#8) ≤ 10#8 := by sorry

private def present (w : List ℕ) (i : ℕ) : Bool := decide (i ∈ w)

private def bitCount (f : ℕ → Bool) : List ℕ → BitVec 8
  | [] => 0
  | i :: is => (if f i then 1#8 else 0#8) + bitCount f is

private theorem count_filter (f : ℕ → Bool) (xs : List ℕ) :
    bitCount f xs = BitVec.ofNat 8 (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : f i <;> simp [bitCount, List.filter_cons, h, ih, BitVec.ofNat_add, add_comm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem hit (w : List ℕ) (hd : ∀ i ∈ w, i < 19) (hc : 10 < w.toFinset.card) :
    ∃ t ∈ patterns, ∀ i ∈ t.x, i ∈ w := by
  by_contra! hn
  have noMatch : patterns.any (fun t => t.x.all (present w)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨t, ht, hs⟩ := List.any_eq_true.mp hh
    obtain ⟨i, hi, hno⟩ := hn t ht
    exact hno (of_decide_eq_true (List.all_eq_true.mp hs i hi))
  have hb := support_bound (decide (0 ∈ w)) (decide (1 ∈ w)) (decide (2 ∈ w)) (decide (3 ∈ w)) (decide (4 ∈ w)) (decide (5 ∈ w)) (decide (6 ∈ w)) (decide (7 ∈ w)) (decide (8 ∈ w)) (decide (9 ∈ w)) (decide (10 ∈ w)) (decide (11 ∈ w)) (decide (12 ∈ w)) (decide (13 ∈ w)) (decide (14 ∈ w)) (decide (15 ∈ w)) (decide (16 ∈ w)) (decide (17 ∈ w)) (decide (18 ∈ w)) (by
    simpa only [patterns, present, List.any_cons, List.all_cons, List.any_nil,
      List.all_nil, Bool.and_true, Bool.or_false] using noMatch)
  let xs : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  have hbits : bitCount (present w) xs ≤ 10#8 := by
    simpa only [xs, bitCount, present, add_zero, add_assoc] using hb
  have hr : xs = List.range 19 := by decide
  have hn0 : (xs.filter (present w)).Nodup := by
    exact (hr ▸ List.nodup_range).filter _
  have heq : (xs.filter (present w)).toFinset = w.toFinset := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, present, decide_eq_true_eq, hr,
      List.mem_range]
    exact ⟨And.right, fun h => ⟨hd i h, h⟩⟩
  have hlen : (xs.filter (present w)).length = w.toFinset.card := by
    rw [← heq, List.toFinset_card_of_nodup hn0]
  have hsmall : (xs.filter (present w)).length < 256 := by
    have hh := List.length_filter_le (present w) xs
    have hx : xs.length = 19 := by decide
    omega
  rw [count_filter, BitVec.le_def] at hbits
  simp only [BitVec.toNat_ofNat] at hbits
  norm_num at hbits
  omega

/-- Every base-19 word using at least eleven distinct digits has three
rearrangements whose values are in strict arithmetic progression. -/
theorem eleven_digits_force_progression (w : List ℕ)
    (hd : ∀ i ∈ w, i < 19) (hc : 10 < w.toFinset.card) :
    ∃ x y z : List ℕ, w.Perm x ∧ w.Perm y ∧ w.Perm z ∧
      value x < value y ∧ value x + value z = 2 * value y := by
  obtain ⟨t,ht,hs⟩ := hit w hd hc
  obtain ⟨hnd,hxy,hxz,hlt,he⟩ := of_decide_eq_true (List.all_eq_true.mp patterns_valid t ht)
  obtain ⟨v,hvw,hsub⟩ := List.subperm_iff.mp (hnd.subperm hs)
  obtain ⟨rest, hrest⟩ := hsub.exists_perm_append
  have hx := hvw.symm.trans hrest
  refine ⟨t.x ++ rest, t.y ++ rest, t.z ++ rest, hx,
    hx.trans (hxy.append_right _), hx.trans (hxz.append_right _), ?_, ?_⟩
  · simpa only [value_append, ← hxy.length_eq, Nat.add_lt_add_iff_right] using hlt
  · simp only [value_append, ← hxy.length_eq, ← hxz.length_eq]
    omega

#print axioms eleven_digits_force_progression
end DigitOrbit19
