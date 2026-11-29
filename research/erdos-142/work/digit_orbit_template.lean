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
@ROWS@]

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

@TREE@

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
