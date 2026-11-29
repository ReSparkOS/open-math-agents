import Mathlib.Tactic
import Mathlib.Data.List.Perm.Subperm

/-!
# Arithmetic progressions among rearrangements of base-19 digits

Words have fixed length, include leading zeros, and are written least significant
digit first. If at least eleven different digits occur, three rearrangements of
the word have distinct values in arithmetic progression. The proof checks 51
explicit short progressions, proves that they cover all eleven-digit supports,
and appends the remaining digits to obtain a progression among the full words.

For length d, the largest progression-free family closed under rearranging
digits has size between 10^d/(81*d+1) and (19 choose 10)*10^d. The upper
bound counts the possible digit alphabets. The lower bound uses an entire
level set of the sum of the squared digits. These results concern a
restricted construction for Erdős #142.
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

-- Each internal node considers whether one digit occurs. A leaf either has at
-- most ten possible digits left or identifies one of the explicit patterns.
private inductive Tree where
  | small
  | found (i : Fin patterns.length)
  | ask (i : ℕ) (included excluded : Tree)

private def verify : Tree → List ℕ → List ℕ → Bool
  | .small, may, _ => decide (may.length ≤ 10)
  | .found i, _, must => patterns[i].x.all (fun j => must.contains j)
  | .ask i a b, may, must =>
    verify a may (i::must) && verify b (may.erase i) must

private theorem verified_tree (t : Tree) (may must w : List ℕ)
    (h : verify t may must = true) (hm : w ⊆ may) (hr : must ⊆ w) :
    w.toFinset.card ≤ 10 ∨ ∃ r ∈ patterns, ∀ i ∈ r.x, i ∈ w := by
  induction t generalizing may must with
  | small =>
    have hs : w.toFinset ⊆ may.toFinset := fun i hi =>
      List.mem_toFinset.mpr (hm (List.mem_toFinset.mp hi))
    exact Or.inl ((Finset.card_le_card hs).trans
      ((List.toFinset_card_le may).trans (of_decide_eq_true h)))
  | found i =>
    refine Or.inr ⟨patterns[i], List.getElem_mem _, fun j hj => hr ?_⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h j hj)
  | ask i a b ha hb =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases hi : i ∈ w
    · exact ha may (i::must) h1 hm (List.cons_subset.mpr ⟨hi,hr⟩)
    · apply hb (may.erase i) must h2 _ hr
      intro j hj
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hm hj)

private def branch0 : Tree := (.ask 3 (.ask 16 (.found ⟨14, by decide⟩) (.ask 15 (.ask 6 (.found ⟨35, by decide⟩) .small) .small)) (.ask 15 (.ask 6 (.found ⟨35, by decide⟩) .small) .small))
private def branch1 : Tree := (.ask 3 (.ask 16 (.found ⟨14, by decide⟩) (.ask 2 (.ask 12 (.found ⟨8, by decide⟩) .small) .small)) (.ask 2 (.ask 9 (.found ⟨10, by decide⟩) .small) .small))
private def branch2 : Tree := (.ask 12 (.ask 2 (.found ⟨8, by decide⟩) (.ask 13 (.found ⟨15, by decide⟩) .small)) (.ask 2 (.ask 13 (.ask 17 (.found ⟨39, by decide⟩) .small) .small) .small))
private def branch3 : Tree := (.ask 9 (.ask 16 (.found ⟨36, by decide⟩) (.ask 5 (.ask 18 (.found ⟨22, by decide⟩) .small) .small)) (.ask 5 (.ask 18 (.found ⟨22, by decide⟩) .small) .small))
private def branch4 : Tree := (.ask 2 (.ask 17 (.ask 13 (.found ⟨39, by decide⟩) .small) .small) .small)
private def branch5 : Tree := (.ask 4 (.ask 13 (.found ⟨19, by decide⟩) (.ask 5 (.found ⟨16, by decide⟩) (.ask 17 (.found ⟨17, by decide⟩) branch0))) (.ask 15 (.ask 6 (.found ⟨35, by decide⟩) (.ask 5 (.found ⟨23, by decide⟩) branch1)) (.ask 3 (.ask 16 (.found ⟨14, by decide⟩) branch2) (.ask 12 branch3 branch4))))
private def branch6 : Tree := (.ask 4 (.found ⟨17, by decide⟩) (.ask 8 (.ask 5 (.found ⟨34, by decide⟩) (.ask 18 (.found ⟨29, by decide⟩) .small)) (.ask 9 (.ask 2 (.found ⟨37, by decide⟩) .small) .small)))
private def branch7 : Tree := (.ask 12 (.ask 9 (.found ⟨36, by decide⟩) (.ask 5 (.ask 18 (.found ⟨22, by decide⟩) .small) .small)) (.ask 8 (.ask 5 (.found ⟨34, by decide⟩) .small) .small))
private def branch8 : Tree := (.ask 8 (.ask 18 (.found ⟨29, by decide⟩) (.ask 5 (.found ⟨34, by decide⟩) .small)) (.ask 2 (.ask 13 (.found ⟨39, by decide⟩) .small) .small))
private def branch9 : Tree := (.ask 8 (.ask 18 (.found ⟨28, by decide⟩) (.ask 5 (.found ⟨34, by decide⟩) .small)) (.ask 15 (.ask 2 (.found ⟨10, by decide⟩) .small) .small))
private def branch10 : Tree := (.ask 8 (.found ⟨34, by decide⟩) (.ask 12 (.ask 18 (.found ⟨22, by decide⟩) .small) .small))
private def branch11 : Tree := (.ask 2 (.ask 8 (.ask 15 (.found ⟨9, by decide⟩) .small) .small) .small)
private def branch12 : Tree := (.ask 6 (.ask 15 (.found ⟨25, by decide⟩) (.ask 7 (.found ⟨24, by decide⟩) (.ask 17 branch6 branch7))) (.ask 17 (.ask 7 (.found ⟨27, by decide⟩) (.ask 4 (.found ⟨17, by decide⟩) branch8)) (.ask 9 (.ask 12 (.found ⟨36, by decide⟩) branch9) (.ask 5 branch10 branch11))))
private def branch13 : Tree := (.ask 2 (.ask 15 (.found ⟨9, by decide⟩) (.ask 13 (.found ⟨39, by decide⟩) .small)) (.ask 3 (.ask 12 (.found ⟨41, by decide⟩) .small) .small))
private def branch14 : Tree := (.ask 6 (.ask 15 (.found ⟨35, by decide⟩) (.ask 9 (.found ⟨37, by decide⟩) .small)) (.ask 3 (.ask 12 (.found ⟨8, by decide⟩) .small) .small))
private def branch15 : Tree := (.ask 15 (.found ⟨35, by decide⟩) (.ask 18 (.ask 7 (.ask 3 (.found ⟨40, by decide⟩) .small) .small) .small))
private def branch16 : Tree := (.ask 3 (.ask 12 (.ask 13 (.found ⟨15, by decide⟩) .small) .small) .small)
private def branch17 : Tree := (.ask 4 (.found ⟨17, by decide⟩) (.ask 8 (.ask 18 (.found ⟨29, by decide⟩) (.ask 7 (.found ⟨26, by decide⟩) branch13)) (.ask 2 (.ask 13 (.found ⟨39, by decide⟩) branch14) (.ask 6 branch15 branch16))))
private def branch18 : Tree := (.ask 8 (.found ⟨9, by decide⟩) (.ask 3 (.ask 12 (.found ⟨8, by decide⟩) .small) .small))
private def branch19 : Tree := (.ask 3 (.ask 7 (.found ⟨40, by decide⟩) (.ask 13 (.ask 4 (.found ⟨12, by decide⟩) .small) .small)) (.ask 9 (.ask 8 (.found ⟨28, by decide⟩) .small) .small))
private def branch20 : Tree := (.ask 3 (.ask 13 (.ask 4 (.found ⟨12, by decide⟩) .small) .small) .small)
private def branch21 : Tree := (.ask 2 (.found ⟨8, by decide⟩) (.ask 18 (.ask 5 (.found ⟨22, by decide⟩) .small) .small))
private def branch22 : Tree := (.ask 7 (.found ⟨40, by decide⟩) (.ask 4 (.ask 13 (.found ⟨12, by decide⟩) .small) .small))
private def branch23 : Tree := (.ask 4 (.ask 13 (.found ⟨12, by decide⟩) .small) .small)
private def branch24 : Tree := (.ask 8 (.found ⟨28, by decide⟩) (.ask 12 (.ask 5 (.found ⟨22, by decide⟩) .small) .small))
private def branch25 : Tree := (.ask 12 (.ask 5 (.found ⟨22, by decide⟩) .small) .small)
private def branch26 : Tree := (.ask 4 (.ask 12 (.ask 13 (.found ⟨45, by decide⟩) .small) .small) .small)
private def branch27 : Tree := (.ask 15 (.ask 6 (.found ⟨35, by decide⟩) (.ask 2 (.ask 9 (.found ⟨10, by decide⟩) branch18) (.ask 18 branch19 branch20))) (.ask 3 (.ask 12 (.ask 13 (.found ⟨15, by decide⟩) branch21) (.ask 18 branch22 branch23)) (.ask 18 (.ask 9 branch24 branch25) (.ask 2 branch26 .small))))
private def branch28 : Tree := (.ask 11 (.found ⟨7, by decide⟩) (.ask 14 (.ask 8 (.found ⟨6, by decide⟩) (.ask 7 (.found ⟨5, by decide⟩) branch5)) (.ask 16 (.ask 3 (.found ⟨14, by decide⟩) branch12) (.ask 17 branch17 branch27))))
private def branch29 : Tree := (.ask 0 (.ask 9 (.found ⟨32, by decide⟩) (.ask 13 (.ask 6 (.found ⟨1, by decide⟩) .small) .small)) (.ask 3 (.ask 9 (.ask 16 (.found ⟨13, by decide⟩) .small) .small) .small))
private def branch30 : Tree := (.ask 3 (.ask 13 (.found ⟨15, by decide⟩) (.ask 2 (.found ⟨8, by decide⟩) .small)) (.ask 9 (.ask 0 (.found ⟨32, by decide⟩) .small) .small))
private def branch31 : Tree := (.ask 9 (.found ⟨32, by decide⟩) (.ask 13 (.ask 6 (.found ⟨1, by decide⟩) .small) .small))
private def branch32 : Tree := (.ask 3 (.ask 9 (.ask 16 (.found ⟨13, by decide⟩) .small) .small) .small)
private def branch33 : Tree := (.ask 15 (.found ⟨23, by decide⟩) (.ask 11 (.ask 18 (.found ⟨21, by decide⟩) (.ask 2 (.found ⟨4, by decide⟩) branch29)) (.ask 12 (.ask 18 (.found ⟨22, by decide⟩) branch30) (.ask 0 branch31 branch32))))
private def branch34 : Tree := (.ask 12 (.found ⟨8, by decide⟩) (.ask 9 (.ask 15 (.found ⟨10, by decide⟩) (.ask 16 (.found ⟨13, by decide⟩) .small)) (.ask 0 (.ask 6 (.found ⟨1, by decide⟩) .small) .small)))
private def branch35 : Tree := (.ask 6 (.ask 0 (.found ⟨1, by decide⟩) (.ask 9 (.ask 15 (.found ⟨10, by decide⟩) .small) .small)) (.ask 9 (.ask 15 (.found ⟨10, by decide⟩) .small) .small))
private def branch36 : Tree := (.ask 0 (.ask 6 (.found ⟨1, by decide⟩) (.ask 18 (.ask 17 (.found ⟨30, by decide⟩) .small) .small)) (.ask 16 (.ask 9 (.found ⟨13, by decide⟩) .small) .small))
private def branch37 : Tree := (.ask 6 (.found ⟨1, by decide⟩) (.ask 17 (.ask 18 (.found ⟨30, by decide⟩) .small) .small))
private def branch38 : Tree := (.ask 16 (.ask 6 (.ask 15 (.found ⟨25, by decide⟩) .small) .small) .small)
private def branch39 : Tree := (.ask 4 (.found ⟨19, by decide⟩) (.ask 2 (.ask 11 (.found ⟨4, by decide⟩) (.ask 3 branch34 branch35)) (.ask 3 (.ask 12 (.found ⟨15, by decide⟩) branch36) (.ask 0 branch37 branch38))))
private def branch40 : Tree := (.ask 3 (.ask 12 (.found ⟨8, by decide⟩) (.ask 16 (.found ⟨13, by decide⟩) .small)) (.ask 17 (.ask 6 (.found ⟨37, by decide⟩) .small) .small))
private def branch41 : Tree := (.ask 12 (.found ⟨8, by decide⟩) (.ask 6 (.ask 15 (.ask 16 (.found ⟨25, by decide⟩) .small) .small) .small))
private def branch42 : Tree := (.ask 6 (.ask 15 (.ask 16 (.found ⟨25, by decide⟩) .small) .small) .small)
private def branch43 : Tree := (.ask 12 (.found ⟨36, by decide⟩) (.ask 6 (.ask 15 (.found ⟨25, by decide⟩) .small) .small))
private def branch44 : Tree := (.ask 15 (.found ⟨25, by decide⟩) (.ask 11 (.ask 17 (.ask 4 (.found ⟨18, by decide⟩) .small) .small) .small))
private def branch45 : Tree := (.ask 11 (.ask 17 (.ask 4 (.found ⟨18, by decide⟩) .small) .small) .small)
private def branch46 : Tree := (.ask 18 (.found ⟨42, by decide⟩) (.ask 4 (.ask 17 (.found ⟨18, by decide⟩) .small) .small))
private def branch47 : Tree := (.ask 17 (.ask 4 (.found ⟨18, by decide⟩) .small) .small)
private def branch48 : Tree := (.ask 17 (.ask 18 (.found ⟨30, by decide⟩) .small) .small)
private def branch49 : Tree := (.ask 2 (.ask 11 (.found ⟨4, by decide⟩) (.ask 9 (.ask 15 (.found ⟨10, by decide⟩) branch40) (.ask 3 branch41 branch42))) (.ask 16 (.ask 9 (.ask 3 (.found ⟨13, by decide⟩) branch43) (.ask 6 branch44 branch45)) (.ask 11 (.ask 3 branch46 branch47) (.ask 0 branch48 .small))))
private def branch50 : Tree := (.ask 8 (.found ⟨6, by decide⟩) (.ask 7 (.found ⟨5, by decide⟩) (.ask 5 (.ask 4 (.found ⟨16, by decide⟩) branch33) (.ask 13 branch39 branch49))))
private def branch51 : Tree := (.ask 13 (.ask 0 (.found ⟨1, by decide⟩) (.ask 3 (.ask 12 (.found ⟨8, by decide⟩) .small) .small)) (.ask 3 (.ask 12 (.found ⟨8, by decide⟩) .small) .small))
private def branch52 : Tree := (.ask 4 (.ask 13 (.found ⟨45, by decide⟩) (.ask 7 (.ask 0 (.found ⟨31, by decide⟩) .small) .small)) (.ask 18 (.ask 5 (.found ⟨22, by decide⟩) .small) .small))
private def branch53 : Tree := (.ask 0 (.ask 4 (.found ⟨31, by decide⟩) (.ask 13 (.found ⟨2, by decide⟩) .small)) (.ask 16 (.ask 17 (.found ⟨27, by decide⟩) .small) .small))
private def branch54 : Tree := (.ask 3 (.ask 4 (.ask 13 (.found ⟨12, by decide⟩) .small) .small) .small)
private def branch55 : Tree := (.ask 9 (.found ⟨10, by decide⟩) (.ask 6 (.ask 16 (.found ⟨25, by decide⟩) (.ask 5 (.found ⟨20, by decide⟩) branch51)) (.ask 12 (.ask 3 (.found ⟨8, by decide⟩) branch52) (.ask 7 branch53 branch54))))
private def branch56 : Tree := (.ask 8 (.found ⟨29, by decide⟩) (.ask 0 (.found ⟨30, by decide⟩) (.ask 9 (.ask 6 (.found ⟨37, by decide⟩) .small) .small)))
private def branch57 : Tree := (.ask 9 (.ask 16 (.found ⟨36, by decide⟩) (.ask 8 (.found ⟨28, by decide⟩) .small)) (.ask 13 (.ask 4 (.found ⟨45, by decide⟩) .small) .small))
private def branch58 : Tree := (.ask 7 (.ask 17 (.found ⟨27, by decide⟩) (.ask 6 (.found ⟨24, by decide⟩) .small)) (.ask 13 (.ask 4 (.found ⟨45, by decide⟩) .small) .small))
private def branch59 : Tree := (.ask 4 (.found ⟨45, by decide⟩) (.ask 0 (.ask 6 (.found ⟨1, by decide⟩) .small) .small))
private def branch60 : Tree := (.ask 17 (.ask 7 (.ask 8 (.found ⟨26, by decide⟩) .small) .small) .small)
private def branch61 : Tree := (.ask 3 (.found ⟨8, by decide⟩) (.ask 18 (.ask 5 (.found ⟨22, by decide⟩) (.ask 17 branch56 branch57)) (.ask 16 (.ask 9 (.found ⟨36, by decide⟩) branch58) (.ask 13 branch59 branch60))))
private def branch62 : Tree := (.ask 0 (.ask 13 (.found ⟨2, by decide⟩) (.ask 18 (.found ⟨30, by decide⟩) .small)) (.ask 9 (.ask 6 (.found ⟨37, by decide⟩) .small) .small))
private def branch63 : Tree := (.ask 0 (.found ⟨30, by decide⟩) (.ask 9 (.ask 6 (.found ⟨37, by decide⟩) .small) .small))
private def branch64 : Tree := (.ask 9 (.found ⟨37, by decide⟩) (.ask 13 (.ask 0 (.found ⟨1, by decide⟩) .small) .small))
private def branch65 : Tree := (.ask 3 (.ask 16 (.ask 9 (.found ⟨13, by decide⟩) .small) .small) .small)
private def branch66 : Tree := (.ask 7 (.found ⟨2, by decide⟩) (.ask 3 (.ask 4 (.found ⟨12, by decide⟩) .small) .small))
private def branch67 : Tree := (.ask 4 (.found ⟨12, by decide⟩) (.ask 16 (.ask 9 (.found ⟨13, by decide⟩) .small) .small))
private def branch68 : Tree := (.ask 16 (.ask 8 (.ask 5 (.found ⟨34, by decide⟩) .small) .small) .small)
private def branch69 : Tree := (.ask 3 (.found ⟨13, by decide⟩) (.ask 8 (.ask 18 (.found ⟨28, by decide⟩) .small) .small))
private def branch70 : Tree := (.ask 6 (.ask 7 (.found ⟨24, by decide⟩) .small) .small)
private def branch71 : Tree := (.ask 9 (.ask 18 (.found ⟨28, by decide⟩) .small) .small)
private def branch72 : Tree := (.ask 17 (.ask 7 (.ask 16 (.found ⟨27, by decide⟩) (.ask 8 (.found ⟨26, by decide⟩) branch62)) (.ask 18 (.ask 8 (.found ⟨29, by decide⟩) branch63) (.ask 6 branch64 branch65))) (.ask 13 (.ask 0 (.ask 6 (.found ⟨1, by decide⟩) branch66) (.ask 3 branch67 branch68)) (.ask 16 (.ask 9 branch69 branch70) (.ask 8 branch71 .small))))
private def branch73 : Tree := (.ask 8 (.ask 5 (.found ⟨34, by decide⟩) (.ask 18 (.found ⟨28, by decide⟩) .small)) (.ask 0 (.ask 13 (.found ⟨2, by decide⟩) .small) .small))
private def branch74 : Tree := (.ask 18 (.ask 12 (.found ⟨22, by decide⟩) (.ask 11 (.found ⟨21, by decide⟩) .small)) (.ask 13 (.ask 0 (.found ⟨2, by decide⟩) .small) .small))
private def branch75 : Tree := (.ask 0 (.found ⟨2, by decide⟩) (.ask 3 (.ask 4 (.found ⟨12, by decide⟩) .small) .small))
private def branch76 : Tree := (.ask 0 (.ask 15 (.ask 4 (.found ⟨31, by decide⟩) .small) .small) .small)
private def branch77 : Tree := (.ask 6 (.found ⟨24, by decide⟩) (.ask 9 (.ask 3 (.found ⟨13, by decide⟩) (.ask 12 (.found ⟨36, by decide⟩) branch73)) (.ask 5 (.ask 8 (.found ⟨34, by decide⟩) branch74) (.ask 13 branch75 branch76))))
private def branch78 : Tree := (.ask 5 (.found ⟨34, by decide⟩) (.ask 6 (.ask 15 (.found ⟨25, by decide⟩) .small) .small))
private def branch79 : Tree := (.ask 15 (.found ⟨25, by decide⟩) (.ask 0 (.ask 13 (.found ⟨1, by decide⟩) .small) .small))
private def branch80 : Tree := (.ask 18 (.ask 4 (.ask 13 (.found ⟨43, by decide⟩) .small) .small) .small)
private def branch81 : Tree := (.ask 3 (.found ⟨13, by decide⟩) (.ask 12 (.found ⟨36, by decide⟩) (.ask 8 (.ask 18 (.found ⟨28, by decide⟩) branch78) (.ask 6 branch79 branch80))))
private def branch82 : Tree := (.ask 18 (.ask 12 (.found ⟨22, by decide⟩) (.ask 11 (.found ⟨21, by decide⟩) .small)) (.ask 13 (.ask 0 (.found ⟨1, by decide⟩) .small) .small))
private def branch83 : Tree := (.ask 12 (.found ⟨22, by decide⟩) (.ask 11 (.found ⟨21, by decide⟩) .small))
private def branch84 : Tree := (.ask 3 (.ask 13 (.ask 4 (.found ⟨12, by decide⟩) .small) .small) .small)
private def branch85 : Tree := (.ask 0 (.found ⟨1, by decide⟩) (.ask 3 (.ask 4 (.found ⟨12, by decide⟩) .small) .small))
private def branch86 : Tree := (.ask 17 (.ask 18 (.ask 8 (.found ⟨29, by decide⟩) .small) .small) .small)
private def branch87 : Tree := (.ask 8 (.found ⟨29, by decide⟩) (.ask 0 (.found ⟨30, by decide⟩) .small))
private def branch88 : Tree := (.ask 4 (.ask 11 (.found ⟨18, by decide⟩) .small) .small)
private def branch89 : Tree := (.ask 13 (.ask 12 (.found ⟨15, by decide⟩) .small) .small)
private def branch90 : Tree := (.ask 5 (.ask 8 (.found ⟨34, by decide⟩) (.ask 6 (.ask 15 (.found ⟨20, by decide⟩) branch82) (.ask 18 branch83 branch84))) (.ask 6 (.ask 15 (.found ⟨25, by decide⟩) (.ask 13 branch85 branch86)) (.ask 17 (.ask 18 branch87 branch88) (.ask 3 branch89 .small))))
private def branch91 : Tree := (.ask 12 (.found ⟨22, by decide⟩) (.ask 6 (.ask 15 (.found ⟨20, by decide⟩) .small) .small))
private def branch92 : Tree := (.ask 11 (.found ⟨18, by decide⟩) (.ask 13 (.ask 3 (.found ⟨12, by decide⟩) .small) .small))
private def branch93 : Tree := (.ask 3 (.ask 12 (.ask 13 (.found ⟨15, by decide⟩) .small) .small) .small)
private def branch94 : Tree := (.ask 8 (.found ⟨29, by decide⟩) (.ask 0 (.found ⟨30, by decide⟩) (.ask 5 (.ask 11 (.found ⟨21, by decide⟩) branch91) (.ask 4 branch92 branch93))))
private def branch95 : Tree := (.ask 15 (.found ⟨20, by decide⟩) (.ask 13 (.ask 0 (.found ⟨1, by decide⟩) .small) .small))
private def branch96 : Tree := (.ask 9 (.ask 8 (.found ⟨28, by decide⟩) .small) .small)
private def branch97 : Tree := (.ask 4 (.found ⟨43, by decide⟩) (.ask 0 (.ask 6 (.found ⟨1, by decide⟩) .small) .small))
private def branch98 : Tree := (.ask 0 (.ask 4 (.ask 7 (.ask 15 (.found ⟨31, by decide⟩) .small) .small) .small) .small)
private def branch99 : Tree := (.ask 7 (.found ⟨2, by decide⟩) (.ask 6 (.found ⟨1, by decide⟩) .small))
private def branch100 : Tree := (.ask 3 (.ask 4 (.found ⟨12, by decide⟩) .small) .small)
private def branch101 : Tree := (.ask 15 (.ask 11 (.ask 8 (.found ⟨33, by decide⟩) .small) .small) .small)
private def branch102 : Tree := (.ask 5 (.ask 12 (.found ⟨22, by decide⟩) (.ask 11 (.found ⟨21, by decide⟩) (.ask 6 branch95 branch96))) (.ask 9 (.ask 8 (.found ⟨28, by decide⟩) (.ask 13 branch97 branch98)) (.ask 13 (.ask 0 branch99 branch100) (.ask 0 branch101 .small))))
private def branch103 : Tree := (.ask 12 (.found ⟨15, by decide⟩) (.ask 4 (.found ⟨12, by decide⟩) .small))
private def branch104 : Tree := (.ask 11 (.ask 4 (.ask 17 (.found ⟨18, by decide⟩) .small) .small) .small)
private def branch105 : Tree := (.ask 5 (.ask 6 (.ask 15 (.found ⟨20, by decide⟩) .small) .small) .small)
private def branch106 : Tree := (.ask 11 (.found ⟨18, by decide⟩) (.ask 7 (.ask 8 (.found ⟨26, by decide⟩) .small) .small))
private def branch107 : Tree := (.ask 7 (.ask 8 (.found ⟨26, by decide⟩) .small) .small)
private def branch108 : Tree := (.ask 6 (.ask 15 (.found ⟨20, by decide⟩) .small) .small)
private def branch109 : Tree := (.ask 0 (.ask 7 (.found ⟨2, by decide⟩) (.ask 6 (.found ⟨1, by decide⟩) (.ask 3 branch103 branch104))) (.ask 3 (.ask 4 (.found ⟨12, by decide⟩) (.ask 12 (.found ⟨15, by decide⟩) branch105)) (.ask 17 (.ask 4 branch106 branch107) (.ask 5 branch108 .small))))
private def branch110 : Tree := (.ask 4 (.found ⟨18, by decide⟩) (.ask 15 (.ask 0 (.found ⟨33, by decide⟩) .small) .small))
private def branch111 : Tree := (.ask 3 (.ask 12 (.found ⟨41, by decide⟩) .small) .small)
private def branch112 : Tree := (.ask 15 (.ask 5 (.ask 6 (.found ⟨20, by decide⟩) .small) .small) .small)
private def branch113 : Tree := (.ask 6 (.ask 15 (.found ⟨20, by decide⟩) .small) .small)
private def branch114 : Tree := (.ask 0 (.ask 11 (.ask 8 (.found ⟨33, by decide⟩) .small) .small) .small)
private def branch115 : Tree := (.ask 11 (.ask 8 (.found ⟨33, by decide⟩) .small) .small)
private def branch116 : Tree := (.ask 11 (.ask 12 (.found ⟨44, by decide⟩) .small) .small)
private def branch117 : Tree := (.ask 17 (.ask 8 (.ask 7 (.found ⟨26, by decide⟩) (.ask 11 branch110 branch111)) (.ask 4 (.ask 11 (.found ⟨18, by decide⟩) branch112) (.ask 5 branch113 .small))) (.ask 15 (.ask 5 (.ask 6 (.found ⟨20, by decide⟩) branch114) (.ask 0 branch115 .small)) (.ask 0 (.ask 3 branch116 .small) .small)))
private def branch118 : Tree := (.ask 2 (.ask 11 (.found ⟨4, by decide⟩) (.ask 15 (.ask 8 (.found ⟨9, by decide⟩) branch55) (.ask 12 branch61 branch72))) (.ask 16 (.ask 7 (.ask 17 (.found ⟨27, by decide⟩) branch77) (.ask 9 branch81 branch90)) (.ask 18 (.ask 17 branch94 branch102) (.ask 13 branch109 branch117))))
private def branch119 : Tree := (.ask 0 (.found ⟨2, by decide⟩) (.ask 2 (.ask 11 (.found ⟨38, by decide⟩) .small) .small))
private def branch120 : Tree := (.ask 0 (.found ⟨1, by decide⟩) (.ask 5 (.ask 18 (.ask 11 (.found ⟨21, by decide⟩) .small) .small) .small))
private def branch121 : Tree := (.ask 14 (.ask 15 (.found ⟨23, by decide⟩) (.ask 2 (.found ⟨46, by decide⟩) .small)) (.ask 18 (.ask 11 (.found ⟨21, by decide⟩) .small) .small))
private def branch122 : Tree := (.ask 8 (.ask 15 (.ask 2 (.found ⟨9, by decide⟩) .small) .small) .small)
private def branch123 : Tree := (.ask 10 (.found ⟨14, by decide⟩) (.ask 7 (.ask 6 (.found ⟨24, by decide⟩) (.ask 17 (.found ⟨27, by decide⟩) branch119)) (.ask 6 (.ask 15 (.found ⟨25, by decide⟩) branch120) (.ask 5 branch121 branch122))))
private def branch124 : Tree := (.ask 8 (.ask 18 (.found ⟨28, by decide⟩) (.ask 15 (.ask 2 (.found ⟨9, by decide⟩) .small) .small)) (.ask 5 (.ask 14 (.found ⟨32, by decide⟩) .small) .small))
private def branch125 : Tree := (.ask 8 (.ask 15 (.found ⟨9, by decide⟩) (.ask 17 (.ask 18 (.found ⟨29, by decide⟩) .small) .small)) (.ask 5 (.ask 14 (.found ⟨46, by decide⟩) .small) .small))
private def branch126 : Tree := (.ask 11 (.ask 18 (.ask 5 (.found ⟨21, by decide⟩) .small) .small) .small)
private def branch127 : Tree := (.ask 7 (.found ⟨2, by decide⟩) (.ask 6 (.found ⟨1, by decide⟩) (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) branch124) (.ask 2 branch125 branch126))))
private def branch128 : Tree := (.ask 11 (.ask 5 (.found ⟨21, by decide⟩) (.ask 14 (.found ⟨42, by decide⟩) .small)) (.ask 15 (.ask 2 (.found ⟨9, by decide⟩) .small) .small))
private def branch129 : Tree := (.ask 14 (.found ⟨42, by decide⟩) (.ask 10 (.ask 7 (.found ⟨40, by decide⟩) .small) .small))
private def branch130 : Tree := (.ask 7 (.found ⟨40, by decide⟩) (.ask 2 (.ask 17 (.found ⟨39, by decide⟩) .small) .small))
private def branch131 : Tree := (.ask 15 (.ask 5 (.ask 14 (.found ⟨23, by decide⟩) .small) .small) .small)
private def branch132 : Tree := (.ask 9 (.found ⟨10, by decide⟩) (.ask 5 (.ask 14 (.found ⟨23, by decide⟩) .small) .small))
private def branch133 : Tree := (.ask 10 (.found ⟨39, by decide⟩) (.ask 7 (.ask 8 (.found ⟨26, by decide⟩) .small) .small))
private def branch134 : Tree := (.ask 5 (.ask 14 (.found ⟨46, by decide⟩) .small) .small)
private def branch135 : Tree := (.ask 6 (.found ⟨20, by decide⟩) (.ask 14 (.found ⟨23, by decide⟩) .small))
private def branch136 : Tree := (.ask 7 (.ask 8 (.ask 17 (.found ⟨26, by decide⟩) .small) .small) .small)
private def branch137 : Tree := (.ask 8 (.ask 17 (.found ⟨26, by decide⟩) .small) .small)
private def branch138 : Tree := (.ask 18 (.ask 8 (.ask 17 (.found ⟨29, by decide⟩) (.ask 9 (.found ⟨28, by decide⟩) branch128)) (.ask 11 (.ask 5 (.found ⟨21, by decide⟩) branch129) (.ask 10 branch130 branch131))) (.ask 2 (.ask 15 (.ask 8 (.found ⟨9, by decide⟩) branch132) (.ask 17 branch133 branch134)) (.ask 5 (.ask 15 branch135 branch136) (.ask 7 branch137 .small))))
private def branch139 : Tree := (.ask 4 (.found ⟨12, by decide⟩) (.ask 12 (.found ⟨15, by decide⟩) (.ask 16 (.ask 9 (.found ⟨13, by decide⟩) branch123) (.ask 0 branch127 branch138))))
private def branch140 : Tree := (.ask 12 (.found ⟨8, by decide⟩) (.ask 15 (.ask 8 (.found ⟨9, by decide⟩) .small) .small))
private def branch141 : Tree := (.ask 15 (.ask 4 (.found ⟨48, by decide⟩) (.ask 14 (.found ⟨23, by decide⟩) .small)) (.ask 18 (.ask 11 (.found ⟨21, by decide⟩) .small) .small))
private def branch142 : Tree := (.ask 0 (.ask 15 (.ask 4 (.found ⟨31, by decide⟩) .small) .small) .small)
private def branch143 : Tree := (.ask 17 (.found ⟨27, by decide⟩) (.ask 6 (.found ⟨24, by decide⟩) (.ask 2 (.ask 11 (.found ⟨38, by decide⟩) branch140) (.ask 5 branch141 branch142))))
private def branch144 : Tree := (.ask 8 (.found ⟨9, by decide⟩) (.ask 5 (.ask 14 (.found ⟨23, by decide⟩) .small) .small))
private def branch145 : Tree := (.ask 14 (.found ⟨23, by decide⟩) (.ask 18 (.ask 11 (.found ⟨21, by decide⟩) .small) .small))
private def branch146 : Tree := (.ask 11 (.ask 17 (.ask 4 (.found ⟨18, by decide⟩) .small) .small) .small)
private def branch147 : Tree := (.ask 5 (.found ⟨22, by decide⟩) (.ask 17 (.ask 8 (.found ⟨29, by decide⟩) .small) .small))
private def branch148 : Tree := (.ask 17 (.ask 8 (.found ⟨41, by decide⟩) .small) .small)
private def branch149 : Tree := (.ask 5 (.found ⟨21, by decide⟩) (.ask 14 (.found ⟨42, by decide⟩) .small))
private def branch150 : Tree := (.ask 4 (.ask 17 (.found ⟨18, by decide⟩) .small) .small)
private def branch151 : Tree := (.ask 4 (.ask 14 (.found ⟨16, by decide⟩) .small) .small)
private def branch152 : Tree := (.ask 15 (.ask 6 (.found ⟨25, by decide⟩) (.ask 2 (.ask 12 (.found ⟨8, by decide⟩) branch144) (.ask 5 branch145 branch146))) (.ask 12 (.ask 2 (.found ⟨8, by decide⟩) (.ask 18 branch147 branch148)) (.ask 11 (.ask 18 branch149 branch150) (.ask 5 branch151 .small))))
private def branch153 : Tree := (.ask 6 (.found ⟨20, by decide⟩) (.ask 11 (.ask 18 (.found ⟨21, by decide⟩) .small) .small))
private def branch154 : Tree := (.ask 17 (.ask 10 (.found ⟨17, by decide⟩) (.ask 11 (.found ⟨18, by decide⟩) .small)) (.ask 7 (.ask 0 (.found ⟨31, by decide⟩) .small) .small))
private def branch155 : Tree := (.ask 18 (.ask 7 (.ask 10 (.found ⟨40, by decide⟩) .small) .small) .small)
private def branch156 : Tree := (.ask 8 (.found ⟨9, by decide⟩) (.ask 9 (.found ⟨10, by decide⟩) (.ask 5 (.ask 14 (.found ⟨23, by decide⟩) branch153) (.ask 4 branch154 branch155))))
private def branch157 : Tree := (.ask 8 (.ask 18 (.found ⟨29, by decide⟩) (.ask 7 (.found ⟨26, by decide⟩) .small)) (.ask 9 (.ask 6 (.found ⟨37, by decide⟩) .small) .small))
private def branch158 : Tree := (.ask 7 (.found ⟨26, by decide⟩) (.ask 9 (.ask 6 (.found ⟨37, by decide⟩) .small) .small))
private def branch159 : Tree := (.ask 6 (.found ⟨37, by decide⟩) (.ask 0 (.ask 10 (.found ⟨3, by decide⟩) .small) .small))
private def branch160 : Tree := (.ask 18 (.ask 11 (.ask 5 (.found ⟨21, by decide⟩) .small) .small) .small)
private def branch161 : Tree := (.ask 14 (.found ⟨42, by decide⟩) (.ask 9 (.ask 8 (.found ⟨28, by decide⟩) .small) .small))
private def branch162 : Tree := (.ask 8 (.found ⟨28, by decide⟩) (.ask 10 (.ask 0 (.found ⟨3, by decide⟩) .small) .small))
private def branch163 : Tree := (.ask 7 (.ask 10 (.found ⟨40, by decide⟩) .small) .small)
private def branch164 : Tree := (.ask 10 (.found ⟨3, by decide⟩) (.ask 5 (.ask 14 (.found ⟨32, by decide⟩) .small) .small))
private def branch165 : Tree := (.ask 4 (.ask 5 (.ask 14 (.found ⟨16, by decide⟩) .small) .small) .small)
private def branch166 : Tree := (.ask 5 (.ask 14 (.found ⟨16, by decide⟩) .small) .small)
private def branch167 : Tree := (.ask 17 (.ask 4 (.ask 10 (.found ⟨17, by decide⟩) (.ask 11 (.found ⟨18, by decide⟩) branch157)) (.ask 8 (.ask 18 (.found ⟨29, by decide⟩) branch158) (.ask 9 branch159 branch160))) (.ask 18 (.ask 11 (.ask 5 (.found ⟨21, by decide⟩) branch161) (.ask 9 branch162 branch163)) (.ask 0 (.ask 9 branch164 branch165) (.ask 4 branch166 .small))))
private def branch168 : Tree := (.ask 4 (.found ⟨16, by decide⟩) (.ask 9 (.ask 8 (.found ⟨28, by decide⟩) .small) .small))
private def branch169 : Tree := (.ask 17 (.found ⟨29, by decide⟩) (.ask 9 (.found ⟨28, by decide⟩) .small))
private def branch170 : Tree := (.ask 10 (.ask 7 (.found ⟨40, by decide⟩) .small) .small)
private def branch171 : Tree := (.ask 11 (.found ⟨21, by decide⟩) (.ask 12 (.found ⟨22, by decide⟩) (.ask 14 (.ask 15 (.found ⟨23, by decide⟩) branch168) (.ask 8 branch169 branch170))))
private def branch172 : Tree := (.ask 14 (.found ⟨42, by decide⟩) (.ask 0 (.ask 15 (.found ⟨33, by decide⟩) .small) .small))
private def branch173 : Tree := (.ask 7 (.ask 10 (.found ⟨40, by decide⟩) .small) .small)
private def branch174 : Tree := (.ask 17 (.found ⟨17, by decide⟩) (.ask 14 (.ask 11 (.found ⟨42, by decide⟩) .small) .small))
private def branch175 : Tree := (.ask 0 (.ask 9 (.found ⟨3, by decide⟩) .small) .small)
private def branch176 : Tree := (.ask 4 (.ask 17 (.found ⟨18, by decide⟩) .small) .small)
private def branch177 : Tree := (.ask 15 (.ask 7 (.ask 0 (.found ⟨31, by decide⟩) .small) .small) .small)
private def branch178 : Tree := (.ask 8 (.ask 17 (.found ⟨29, by decide⟩) (.ask 9 (.found ⟨28, by decide⟩) (.ask 11 branch172 branch173))) (.ask 10 (.ask 7 (.found ⟨40, by decide⟩) (.ask 4 branch174 branch175)) (.ask 11 (.ask 14 (.found ⟨42, by decide⟩) branch176) (.ask 4 branch177 .small))))
private def branch179 : Tree := (.ask 7 (.found ⟨26, by decide⟩) (.ask 12 (.found ⟨41, by decide⟩) .small))
private def branch180 : Tree := (.ask 5 (.ask 14 (.found ⟨16, by decide⟩) .small) .small)
private def branch181 : Tree := (.ask 15 (.ask 5 (.ask 14 (.found ⟨23, by decide⟩) .small) .small) .small)
private def branch182 : Tree := (.ask 14 (.found ⟨23, by decide⟩) (.ask 6 (.found ⟨20, by decide⟩) .small))
private def branch183 : Tree := (.ask 0 (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small) .small)
private def branch184 : Tree := (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small)
private def branch185 : Tree := (.ask 4 (.ask 10 (.found ⟨17, by decide⟩) (.ask 11 (.found ⟨18, by decide⟩) (.ask 8 branch179 branch180))) (.ask 8 (.ask 7 (.found ⟨26, by decide⟩) (.ask 12 (.found ⟨41, by decide⟩) branch181)) (.ask 5 (.ask 15 branch182 branch183) (.ask 0 branch184 .small))))
private def branch186 : Tree := (.ask 0 (.ask 9 (.found ⟨32, by decide⟩) .small) .small)
private def branch187 : Tree := (.ask 0 (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small) .small)
private def branch188 : Tree := (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small)
private def branch189 : Tree := (.ask 15 (.ask 4 (.ask 7 (.found ⟨31, by decide⟩) .small) .small) .small)
private def branch190 : Tree := (.ask 4 (.ask 7 (.found ⟨31, by decide⟩) .small) .small)
private def branch191 : Tree := (.ask 14 (.ask 15 (.found ⟨47, by decide⟩) .small) .small)
private def branch192 : Tree := (.ask 5 (.ask 14 (.ask 15 (.found ⟨23, by decide⟩) (.ask 4 (.found ⟨16, by decide⟩) branch186)) (.ask 15 (.ask 6 (.found ⟨20, by decide⟩) branch187) (.ask 0 branch188 .small))) (.ask 0 (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) branch189) (.ask 15 branch190 .small)) (.ask 4 (.ask 6 branch191 .small) .small)))
private def branch193 : Tree := (.ask 16 (.ask 9 (.found ⟨13, by decide⟩) (.ask 10 (.found ⟨14, by decide⟩) (.ask 7 branch143 branch152))) (.ask 2 (.ask 12 (.found ⟨8, by decide⟩) (.ask 15 branch156 branch167)) (.ask 18 (.ask 5 branch171 branch178) (.ask 17 branch185 branch192))))
private def branch194 : Tree := (.ask 14 (.found ⟨19, by decide⟩) (.ask 9 (.ask 18 (.found ⟨43, by decide⟩) .small) .small))
private def branch195 : Tree := (.ask 14 (.found ⟨16, by decide⟩) (.ask 15 (.ask 6 (.found ⟨20, by decide⟩) .small) .small))
private def branch196 : Tree := (.ask 15 (.ask 0 (.found ⟨31, by decide⟩) .small) .small)
private def branch197 : Tree := (.ask 10 (.found ⟨17, by decide⟩) (.ask 11 (.found ⟨18, by decide⟩) (.ask 13 (.ask 0 (.found ⟨2, by decide⟩) branch194) (.ask 5 branch195 branch196))))
private def branch198 : Tree := (.ask 2 (.ask 6 (.found ⟨37, by decide⟩) (.ask 15 (.found ⟨10, by decide⟩) .small)) (.ask 5 (.ask 14 (.found ⟨32, by decide⟩) .small) .small))
private def branch199 : Tree := (.ask 15 (.ask 6 (.found ⟨20, by decide⟩) (.ask 14 (.found ⟨23, by decide⟩) .small)) (.ask 18 (.ask 11 (.found ⟨21, by decide⟩) .small) .small))
private def branch200 : Tree := (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small) .small)
private def branch201 : Tree := (.ask 15 (.found ⟨10, by decide⟩) (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small))
private def branch202 : Tree := (.ask 12 (.found ⟨11, by decide⟩) (.ask 5 (.ask 18 (.found ⟨21, by decide⟩) .small) .small))
private def branch203 : Tree := (.ask 10 (.ask 13 (.found ⟨39, by decide⟩) .small) .small)
private def branch204 : Tree := (.ask 11 (.found ⟨21, by decide⟩) (.ask 12 (.found ⟨22, by decide⟩) .small))
private def branch205 : Tree := (.ask 15 (.ask 6 (.found ⟨20, by decide⟩) .small) .small)
private def branch206 : Tree := (.ask 9 (.ask 18 (.found ⟨50, by decide⟩) .small) .small)
private def branch207 : Tree := (.ask 0 (.ask 13 (.found ⟨2, by decide⟩) (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) branch198) (.ask 5 branch199 branch200))) (.ask 2 (.ask 9 (.ask 6 (.found ⟨37, by decide⟩) branch201) (.ask 11 branch202 branch203)) (.ask 5 (.ask 18 branch204 branch205) (.ask 6 branch206 .small))))
private def branch208 : Tree := (.ask 18 (.found ⟨29, by decide⟩) (.ask 2 (.ask 15 (.found ⟨9, by decide⟩) .small) .small))
private def branch209 : Tree := (.ask 2 (.ask 9 (.ask 15 (.found ⟨10, by decide⟩) .small) .small) .small)
private def branch210 : Tree := (.ask 13 (.found ⟨43, by decide⟩) (.ask 2 (.ask 15 (.found ⟨10, by decide⟩) .small) .small))
private def branch211 : Tree := (.ask 5 (.ask 12 (.found ⟨22, by decide⟩) .small) .small)
private def branch212 : Tree := (.ask 5 (.found ⟨20, by decide⟩) (.ask 16 (.found ⟨25, by decide⟩) .small))
private def branch213 : Tree := (.ask 0 (.ask 13 (.found ⟨1, by decide⟩) .small) .small)
private def branch214 : Tree := (.ask 15 (.ask 8 (.found ⟨9, by decide⟩) .small) .small)
private def branch215 : Tree := (.ask 14 (.ask 5 (.found ⟨16, by decide⟩) (.ask 13 (.found ⟨19, by decide⟩) (.ask 8 branch208 branch209))) (.ask 18 (.ask 8 (.found ⟨29, by decide⟩) (.ask 9 branch210 branch211)) (.ask 6 (.ask 15 branch212 branch213) (.ask 2 branch214 .small))))
private def branch216 : Tree := (.ask 6 (.found ⟨20, by decide⟩) (.ask 14 (.found ⟨23, by decide⟩) .small))
private def branch217 : Tree := (.ask 0 (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small) .small)
private def branch218 : Tree := (.ask 15 (.found ⟨10, by decide⟩) (.ask 10 (.ask 0 (.found ⟨3, by decide⟩) .small) .small))
private def branch219 : Tree := (.ask 10 (.found ⟨39, by decide⟩) (.ask 6 (.ask 0 (.found ⟨1, by decide⟩) .small) .small))
private def branch220 : Tree := (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small)
private def branch221 : Tree := (.ask 13 (.found ⟨1, by decide⟩) (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small))
private def branch222 : Tree := (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small)
private def branch223 : Tree := (.ask 15 (.ask 16 (.found ⟨25, by decide⟩) .small) .small)
private def branch224 : Tree := (.ask 5 (.ask 11 (.found ⟨21, by decide⟩) (.ask 12 (.found ⟨22, by decide⟩) (.ask 15 branch216 branch217))) (.ask 2 (.ask 9 (.ask 6 (.found ⟨37, by decide⟩) branch218) (.ask 13 branch219 branch220)) (.ask 0 (.ask 6 branch221 branch222) (.ask 6 branch223 .small))))
private def branch225 : Tree := (.ask 5 (.found ⟨20, by decide⟩) (.ask 16 (.found ⟨25, by decide⟩) .small))
private def branch226 : Tree := (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small)
private def branch227 : Tree := (.ask 0 (.ask 13 (.found ⟨1, by decide⟩) .small) .small)
private def branch228 : Tree := (.ask 0 (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small) .small)
private def branch229 : Tree := (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small)
private def branch230 : Tree := (.ask 2 (.ask 9 (.found ⟨10, by decide⟩) (.ask 8 (.found ⟨9, by decide⟩) (.ask 6 branch225 branch226))) (.ask 6 (.ask 5 (.found ⟨20, by decide⟩) (.ask 16 (.found ⟨25, by decide⟩) branch227)) (.ask 5 (.ask 14 (.found ⟨23, by decide⟩) branch228) (.ask 0 branch229 .small))))
private def branch231 : Tree := (.ask 0 (.found ⟨1, by decide⟩) (.ask 10 (.found ⟨39, by decide⟩) .small))
private def branch232 : Tree := (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small)
private def branch233 : Tree := (.ask 0 (.ask 9 (.found ⟨3, by decide⟩) .small) .small)
private def branch234 : Tree := (.ask 12 (.found ⟨11, by decide⟩) .small)
private def branch235 : Tree := (.ask 6 (.ask 13 (.found ⟨1, by decide⟩) .small) .small)
private def branch236 : Tree := (.ask 13 (.found ⟨1, by decide⟩) .small)
private def branch237 : Tree := (.ask 8 (.ask 16 (.found ⟨49, by decide⟩) .small) .small)
private def branch238 : Tree := (.ask 2 (.ask 6 (.ask 9 (.found ⟨37, by decide⟩) (.ask 13 branch231 branch232)) (.ask 10 (.ask 13 (.found ⟨39, by decide⟩) branch233) (.ask 11 branch234 .small))) (.ask 0 (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) branch235) (.ask 6 branch236 .small)) (.ask 5 (.ask 6 branch237 .small) .small)))
private def branch239 : Tree := (.ask 7 (.ask 8 (.found ⟨26, by decide⟩) (.ask 16 (.found ⟨27, by decide⟩) (.ask 4 branch197 branch207))) (.ask 4 (.ask 11 (.found ⟨18, by decide⟩) (.ask 10 (.found ⟨17, by decide⟩) branch215)) (.ask 18 (.ask 8 (.found ⟨29, by decide⟩) branch224) (.ask 15 branch230 branch238))))
private def branch240 : Tree := (.ask 12 (.found ⟨11, by decide⟩) (.ask 18 (.found ⟨21, by decide⟩) .small))
private def branch241 : Tree := (.ask 12 (.ask 18 (.found ⟨22, by decide⟩) .small) .small)
private def branch242 : Tree := (.ask 9 (.ask 8 (.found ⟨28, by decide⟩) .small) .small)
private def branch243 : Tree := (.ask 4 (.found ⟨31, by decide⟩) (.ask 13 (.found ⟨2, by decide⟩) .small))
private def branch244 : Tree := (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small)
private def branch245 : Tree := (.ask 7 (.ask 16 (.found ⟨48, by decide⟩) .small) .small)
private def branch246 : Tree := (.ask 2 (.ask 9 (.found ⟨10, by decide⟩) (.ask 8 (.found ⟨9, by decide⟩) (.ask 11 branch240 branch241))) (.ask 18 (.ask 11 (.found ⟨21, by decide⟩) (.ask 12 (.found ⟨22, by decide⟩) branch242)) (.ask 0 (.ask 7 branch243 branch244) (.ask 4 branch245 .small))))
private def branch247 : Tree := (.ask 13 (.found ⟨1, by decide⟩) (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small))
private def branch248 : Tree := (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small)
private def branch249 : Tree := (.ask 7 (.ask 16 (.found ⟨38, by decide⟩) .small) .small)
private def branch250 : Tree := (.ask 7 (.ask 13 (.found ⟨2, by decide⟩) .small) .small)
private def branch251 : Tree := (.ask 8 (.found ⟨9, by decide⟩) (.ask 6 (.ask 16 (.found ⟨25, by decide⟩) (.ask 0 branch247 branch248)) (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) branch249) (.ask 0 branch250 .small))))
private def branch252 : Tree := (.ask 10 (.found ⟨3, by decide⟩) (.ask 8 (.ask 18 (.found ⟨28, by decide⟩) .small) .small))
private def branch253 : Tree := (.ask 4 (.ask 7 (.found ⟨31, by decide⟩) .small) .small)
private def branch254 : Tree := (.ask 14 (.found ⟨19, by decide⟩) (.ask 9 (.ask 18 (.found ⟨43, by decide⟩) .small) .small))
private def branch255 : Tree := (.ask 8 (.ask 9 (.ask 18 (.found ⟨28, by decide⟩) .small) .small) .small)
private def branch256 : Tree := (.ask 9 (.ask 18 (.found ⟨28, by decide⟩) .small) .small)
private def branch257 : Tree := (.ask 16 (.found ⟨25, by decide⟩) (.ask 0 (.ask 13 (.found ⟨1, by decide⟩) (.ask 9 branch252 branch253)) (.ask 4 (.ask 13 branch254 branch255) (.ask 8 branch256 .small))))
private def branch258 : Tree := (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) .small) .small)
private def branch259 : Tree := (.ask 8 (.ask 18 (.found ⟨28, by decide⟩) .small) .small)
private def branch260 : Tree := (.ask 11 (.found ⟨33, by decide⟩) .small)
private def branch261 : Tree := (.ask 9 (.ask 18 (.found ⟨43, by decide⟩) .small) .small)
private def branch262 : Tree := (.ask 9 (.ask 18 (.found ⟨28, by decide⟩) .small) .small)
private def branch263 : Tree := (.ask 18 (.found ⟨28, by decide⟩) .small)
private def branch264 : Tree := (.ask 0 (.ask 7 (.ask 13 (.found ⟨2, by decide⟩) (.ask 4 (.found ⟨31, by decide⟩) branch258)) (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) branch259) (.ask 8 branch260 .small))) (.ask 4 (.ask 13 (.ask 14 (.found ⟨19, by decide⟩) branch261) (.ask 8 branch262 .small)) (.ask 8 (.ask 9 branch263 .small) .small)))
private def branch265 : Tree := (.ask 4 (.found ⟨43, by decide⟩) (.ask 8 (.found ⟨28, by decide⟩) .small))
private def branch266 : Tree := (.ask 14 (.ask 4 (.found ⟨19, by decide⟩) .small) .small)
private def branch267 : Tree := (.ask 11 (.ask 12 (.ask 2 (.found ⟨11, by decide⟩) .small) .small) .small)
private def branch268 : Tree := (.ask 12 (.ask 2 (.found ⟨11, by decide⟩) .small) .small)
private def branch269 : Tree := (.ask 6 (.found ⟨1, by decide⟩) (.ask 9 (.ask 10 (.found ⟨3, by decide⟩) (.ask 18 branch265 branch266)) (.ask 4 (.ask 14 (.found ⟨19, by decide⟩) branch267) (.ask 11 branch268 .small))))
private def branch270 : Tree := (.ask 11 (.found ⟨21, by decide⟩) (.ask 12 (.found ⟨22, by decide⟩) .small))
private def branch271 : Tree := (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small) .small)
private def branch272 : Tree := (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small) .small)
private def branch273 : Tree := (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small)
private def branch274 : Tree := (.ask 10 (.found ⟨3, by decide⟩) (.ask 5 (.ask 14 (.found ⟨32, by decide⟩) (.ask 18 branch270 branch271)) (.ask 8 (.ask 18 (.found ⟨28, by decide⟩) branch272) (.ask 2 branch273 .small))))
private def branch275 : Tree := (.ask 4 (.ask 14 (.found ⟨16, by decide⟩) .small) .small)
private def branch276 : Tree := (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small) .small)
private def branch277 : Tree := (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small)
private def branch278 : Tree := (.ask 7 (.ask 16 (.found ⟨38, by decide⟩) .small) .small)
private def branch279 : Tree := (.ask 7 (.ask 16 (.found ⟨24, by decide⟩) .small) .small)
private def branch280 : Tree := (.ask 16 (.found ⟨24, by decide⟩) .small)
private def branch281 : Tree := (.ask 5 (.ask 18 (.ask 11 (.found ⟨21, by decide⟩) (.ask 12 (.found ⟨22, by decide⟩) branch275)) (.ask 4 (.ask 14 (.found ⟨16, by decide⟩) branch276) (.ask 2 branch277 .small))) (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) branch278) (.ask 6 branch279 .small)) (.ask 6 (.ask 7 branch280 .small) .small)))
private def branch282 : Tree := (.ask 9 (.ask 8 (.found ⟨28, by decide⟩) .small) .small)
private def branch283 : Tree := (.ask 9 (.found ⟨28, by decide⟩) .small)
private def branch284 : Tree := (.ask 11 (.found ⟨21, by decide⟩) (.ask 12 (.found ⟨22, by decide⟩) (.ask 4 (.ask 14 (.found ⟨16, by decide⟩) branch282) (.ask 8 branch283 .small))))
private def branch285 : Tree := (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small) .small)
private def branch286 : Tree := (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small)
private def branch287 : Tree := (.ask 7 (.ask 16 (.found ⟨38, by decide⟩) .small) .small)
private def branch288 : Tree := (.ask 13 (.ask 14 (.found ⟨19, by decide⟩) .small) .small)
private def branch289 : Tree := (.ask 14 (.found ⟨19, by decide⟩) .small)
private def branch290 : Tree := (.ask 9 (.ask 8 (.found ⟨28, by decide⟩) (.ask 4 (.ask 13 (.found ⟨43, by decide⟩) branch285) (.ask 2 branch286 .small))) (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) branch287) (.ask 4 branch288 .small)) (.ask 4 (.ask 13 branch289 .small) .small)))
private def branch291 : Tree := (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) .small) .small)
private def branch292 : Tree := (.ask 7 (.ask 16 (.found ⟨38, by decide⟩) .small) .small)
private def branch293 : Tree := (.ask 7 (.ask 16 (.found ⟨24, by decide⟩) .small) .small)
private def branch294 : Tree := (.ask 16 (.found ⟨24, by decide⟩) .small)
private def branch295 : Tree := (.ask 14 (.ask 5 (.found ⟨16, by decide⟩) (.ask 13 (.found ⟨19, by decide⟩) (.ask 2 branch291 .small))) (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) branch292) (.ask 6 branch293 .small)) (.ask 6 (.ask 7 branch294 .small) .small)))
private def branch296 : Tree := (.ask 16 (.found ⟨38, by decide⟩) .small)
private def branch297 : Tree := (.ask 16 (.found ⟨24, by decide⟩) .small)
private def branch298 : Tree := (.ask 2 (.ask 11 (.ask 12 (.found ⟨11, by decide⟩) (.ask 7 branch296 .small)) (.ask 6 (.ask 7 branch297 .small) .small)) (.ask 6 (.ask 7 (.ask 16 (.found ⟨24, by decide⟩) .small) .small) .small))
private def branch299 : Tree := (.ask 15 (.ask 5 (.ask 6 (.found ⟨20, by decide⟩) (.ask 14 (.found ⟨23, by decide⟩) branch246)) (.ask 2 (.ask 9 (.found ⟨10, by decide⟩) branch251) (.ask 6 branch257 branch264))) (.ask 0 (.ask 13 (.ask 7 (.found ⟨2, by decide⟩) branch269) (.ask 9 branch274 branch281)) (.ask 18 (.ask 5 branch284 branch290) (.ask 4 branch295 branch298))))

private def searchTree : Tree := (.ask 1 (.ask 10 (.ask 0 (.found ⟨0, by decide⟩) branch28) (.ask 14 branch50 branch118)) (.ask 3 (.ask 13 branch139 branch193) (.ask 17 branch239 branch299)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem checked : verify searchTree (List.range 19) [] = true := by decide

private theorem hit (w : List ℕ) (hd : ∀ i ∈ w, i < 19) (hc : 10 < w.toFinset.card) :
    ∃ t ∈ patterns, ∀ i ∈ t.x, i ∈ w := by
  exact (verified_tree searchTree (List.range 19) [] w checked
    (fun i hi => List.mem_range.mpr (hd i hi)) (List.nil_subset _)).resolve_left
    (Nat.not_le_of_gt hc)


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

/-- All words of length `d` with letters in `s`. -/
def words (s : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d+1 => (s ×ˢ words s d).image (fun p => p.1 :: p.2)

private theorem in_words (s : Finset ℕ) (w : List ℕ) (h : ∀ i ∈ w, i ∈ s) :
    w ∈ words s w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    exact Finset.mem_image.mpr ⟨(a,w), Finset.mem_product.mpr
      ⟨h a (by simp), ih (fun i hi => h i (by simp [hi]))⟩, rfl⟩

private theorem words_card (s : Finset ℕ) : ∀ d, (words s d).card ≤ s.card^d
  | 0 => by simp [words]
  | d+1 => by
    calc
      _ ≤ (s ×ˢ words s d).card := Finset.card_image_le
      _ = s.card * (words s d).card := Finset.card_product _ _
      _ ≤ s.card * s.card^d := Nat.mul_le_mul_left _ (words_card s d)
      _ = _ := by ring

private theorem count_family (d : ℕ) (A : Finset (List ℕ)) (U : Finset ℕ)
    (hu : 10 ≤ U.card)
    (hd : ∀ w ∈ A, w.length = d ∧ w.toFinset ⊆ U ∧ w.toFinset.card ≤ 10) :
    A.card ≤ Nat.choose U.card 10 * 10^d := by
  let covers := U.powersetCard 10
  have covered : A ⊆ covers.biUnion (fun s => words s d) := by
    intro w hw
    obtain ⟨hl,sub,hs⟩ := hd w hw
    obtain ⟨s,hwsub,hs19,hcard⟩ := Finset.exists_subsuperset_card_eq sub hs hu
    apply Finset.mem_biUnion.mpr
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨hs19,hcard⟩, ?_⟩
    rw [← hl]
    exact in_words s w (fun i hi => hwsub (List.mem_toFinset.mpr hi))
  calc
    _ ≤ (covers.biUnion (fun s => words s d)).card := Finset.card_le_card covered
    _ ≤ ∑ s ∈ covers, (words s d).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ covers, 10^d := Finset.sum_le_sum (fun s hs => by
      simpa only [(Finset.mem_powersetCard.mp hs).2] using words_card s d)
    _ = _ := by simp [covers]

/-- A uniform upper bound for permutation-invariant progression-free sets
of `d`-digit words, allowing leading zeros. -/
theorem symmetric_family_bound (d : ℕ) (A : Finset (List ℕ))
    (hd : ∀ w ∈ A, w.length = d ∧ ∀ i ∈ w, i < 19)
    (hsym : ∀ w ∈ A, ∀ v, w.Perm v → v ∈ A)
    (hfree : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, value x + value z = 2*value y → ¬value x < value y) :
    A.card ≤ Nat.choose 19 10 * 10^d := by
  have h := count_family d A (Finset.range 19) (by simp) (by
    intro w hw
    obtain ⟨hl,hbase⟩ := hd w hw
    refine ⟨hl, (fun i hi => Finset.mem_range.mpr (hbase i (List.mem_toFinset.mp hi))), ?_⟩
    by_contra! h
    obtain ⟨x,y,z,hx,hy,hz,hlt,he⟩ := eleven_digits_force_progression w hbase h
    exact hfree x (hsym w hw x hx) y (hsym w hw y hy) z (hsym w hw z hz) he hlt)
  simpa only [Finset.card_range] using h

#print axioms symmetric_family_bound

private def energy (w : List ℕ) := (w.map fun a => a^2).sum

private theorem energy_cons (a : ℕ) (w : List ℕ) :
    energy (a::w) = a^2 + energy w := by simp [energy]

private theorem energy_bound (w : List ℕ) (h : ∀ a ∈ w, a < 10) :
    energy w ≤ 81*w.length := by
  induction w with
  | nil => simp [energy]
  | cons a w ih =>
    have ha := Nat.pow_le_pow_left (show a ≤ 9 by have := h a (by simp); omega) 2
    have hw := ih (fun i hi => h i (by simp [hi]))
    rw [energy_cons, List.length_cons]
    omega

-- With digits 0,...,9 there is no carry in a sum. Strict convexity of the
-- square makes a nonconstant midpoint progression impossible on one level.
private theorem energy_midpoint (x y z : List ℕ)
    (lx : x.length = y.length) (lz : z.length = y.length)
    (hx : ∀ i ∈ x, i < 10) (hy : ∀ i ∈ y, i < 10) (hz : ∀ i ∈ z, i < 10)
    (he : value x + value z = 2 * value y) :
    2*energy y ≤ energy x + energy z ∧
    (2*energy y = energy x + energy z → x=y) := by
  induction x generalizing y z with
  | nil =>
    cases y <;> cases z <;> simp_all [energy]
  | cons a xs ih =>
    cases y with
    | nil => simp at lx
    | cons b ys =>
      cases z with
      | nil => simp at lz
      | cons c zs =>
        simp only [List.length_cons, Nat.succ.injEq] at lx lz
        simp only [value] at he
        have ha := hx a (by simp)
        have hb := hy b (by simp)
        have hc := hz c (by simp)
        have head : a+c = 2*b := by omega
        have tail : value xs + value zs = 2 * value ys := by omega
        obtain ⟨et, strict⟩ := ih ys zs lx lz
          (fun i hi => hx i (by simp [hi])) (fun i hi => hy i (by simp [hi]))
          (fun i hi => hz i (by simp [hi])) tail
        have headZ : (a:ℤ)+c=2*b := by exact_mod_cast head
        have ident : (a:ℤ)^2+(c:ℤ)^2-2*(b:ℤ)^2 = 2*((a:ℤ)-b)^2 := by
          have ec : (c:ℤ) = 2*(b:ℤ)-a := by omega
          rw [ec]; ring
        have headleZ : 2*(b:ℤ)^2 ≤ (a:ℤ)^2+(c:ℤ)^2 := by
          nlinarith [sq_nonneg ((a:ℤ)-b)]
        have headle : 2*b^2 ≤ a^2+c^2 := by exact_mod_cast headleZ
        simp only [energy_cons]
        constructor
        · omega
        · intro eqn
          have hsq : 2*b^2 = a^2+c^2 := by omega
          have hsqZ : 2*(b:ℤ)^2 = (a:ℤ)^2+(c:ℤ)^2 := by exact_mod_cast hsq
          have hzero : ((a:ℤ)-b)^2 = 0 := by omega
          have hab : a = b := by
            have := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hzero
            omega
          rw [hab, strict (by omega)]

private theorem words_spec {s : Finset ℕ} {d : ℕ} {w : List ℕ} (h : w ∈ words s d) :
    w.length = d ∧ ∀ i ∈ w, i ∈ s := by
  induction d generalizing w with
  | zero =>
    have := Finset.mem_singleton.mp h
    subst w; simp
  | succ d ih =>
    obtain ⟨⟨a,v⟩, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hv⟩ := Finset.mem_product.mp hp
    obtain ⟨hl,hs⟩ := ih hv
    exact ⟨by simp [hl], fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ ha) (hs i)⟩

private theorem words_exact (s : Finset ℕ) : ∀ d, (words s d).card = s.card^d
  | 0 => by simp [words]
  | d+1 => by
    have hi : Function.Injective (fun p : ℕ × List ℕ => p.1 :: p.2) := by
      rintro ⟨a,v⟩ ⟨b,w⟩ eqn
      simpa using eqn
    rw [words, Finset.card_image_of_injective _ hi, Finset.card_product, words_exact s d]
    ring

/-- A matching exponential lower bound. The witness is an energy level on
the ten digits 0 through 9, hence is closed under all digit permutations. -/
theorem symmetric_family_lower (d : ℕ) :
    ∃ A : Finset (List ℕ),
      (∀ w ∈ A, w.length = d ∧ ∀ i ∈ w, i < 19) ∧
      (∀ w ∈ A, ∀ v, w.Perm v → v ∈ A) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, value x + value z = 2*value y → ¬value x < value y) ∧
      10^d ≤ (81*d+1)*A.card := by
  let S := words (Finset.range 10) d
  let levels := Finset.range (81*d+1)
  let fiber := fun e => S.filter (fun w => energy w = e)
  have spec {w} (hw : w ∈ S) : w.length=d ∧ ∀ i ∈ w, i<10 :=
    ⟨(words_spec hw).1, fun i hi => Finset.mem_range.mp ((words_spec hw).2 i hi)⟩
  have maps (w) (hw : w ∈ S) : energy w ∈ levels := by
    have := energy_bound w (spec hw).2
    apply Finset.mem_range.mpr
    have hl := (spec hw).1
    omega
  obtain ⟨e,he,hmax⟩ := levels.exists_max_image (fun e => (fiber e).card)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨fiber e, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hl,hs⟩ := spec (Finset.mem_filter.mp hw).1
    exact ⟨hl, fun i hi => (hs i hi).trans (by decide)⟩
  · intro w hw v hv
    obtain ⟨hwS,hwE⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hl := (hv.length_eq.symm.trans (spec hwS).1)
      change v ∈ words (Finset.range 10) d
      rw [← hl]
      exact in_words _ v (fun i hi => Finset.mem_range.mpr
        ((spec hwS).2 i (hv.mem_iff.mpr hi)))
    · exact (hv.map (fun i => i^2)).sum_eq.symm.trans hwE
  · intro x hx y hy z hz heq
    obtain ⟨xS,xe⟩ := Finset.mem_filter.mp hx
    obtain ⟨yS,ye⟩ := Finset.mem_filter.mp hy
    obtain ⟨zS,ze⟩ := Finset.mem_filter.mp hz
    have eqw := (energy_midpoint x y z ((spec xS).1.trans (spec yS).1.symm)
      ((spec zS).1.trans (spec yS).1.symm) (spec xS).2 (spec yS).2 (spec zS).2 heq).2
      (by omega)
    simp [eqw]
  · have hc : S.card = 10^d := by simp [S, words_exact]
    have hl : levels.card = 81*d+1 := Finset.card_range _
    have cover : S ⊆ levels.biUnion fiber := fun w hw =>
      Finset.mem_biUnion.mpr ⟨energy w, maps w hw, Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
    calc
      _ = S.card := hc.symm
      _ ≤ (levels.biUnion fiber).card := Finset.card_le_card cover
      _ ≤ ∑ j ∈ levels, (fiber j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ levels, (fiber e).card := Finset.sum_le_sum hmax
      _ = _ := by simp [hl]

#print axioms symmetric_family_lower
end DigitOrbit19
