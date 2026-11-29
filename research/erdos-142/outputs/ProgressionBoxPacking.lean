import Mathlib.Tactic
import Mathlib.Data.Int.Interval

/-!
# Packing translates of boxes inside a progression-free set

If a set of integers in [0,N) avoids length-k arithmetic progressions, and
contains B translates of a box with k-1 choices in every direction, enlarging
each side to k choices gives distinct integers across every translate. Thus
B * k^r ≤ N + sum of the directions. Directions are positive integers and
r is the number of directions. The parameter K below is k-2.

For one starting point and k=3, the injectivity assertion is the forward
implication of Proposition 4.1 in Samuel Korsky's preprint
"Arithmetic Progression-Free Subset-Sum Sets" (arXiv:2606.24139).
-/
namespace ProgressionBoxPacking

def NoProgression (k : ℕ) (A : Set ℤ) : Prop :=
  ∀ a h : ℤ, (∀ j : ℕ, j<k → a+(j:ℤ)*h ∈ A) → h=0

def dot {r : ℕ} (H v : Fin r → ℤ) := ∑ i, v i * H i

def inside {r : ℕ} (K : ℤ) (u : Fin r → ℤ) : Prop := ∀ i, 0≤u i ∧ u i≤K

private theorem dot_update {r : ℕ} (H v : Fin r → ℤ) (i : Fin r) (a : ℤ) :
    dot H (Function.update v i a) = dot H v + (a-v i)*H i := by
  classical
  unfold dot
  calc
    _ = ∑ j, (v j*H j + if j=i then (a-v i)*H i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases eq : j=i
      · subst j; simp; ring
      · simp [eq]
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem dot_line {r : ℕ} (H p s : Fin r → ℤ) (j : ℤ) :
    dot H (fun i => p i+j*s i) = dot H p+j*dot H s := by
  simp only [dot, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem inside_update {r : ℕ} {K a : ℤ} {u : Fin r → ℤ} (hu : inside K u)
    (i : Fin r) (ha : 0≤a ∧ a≤K) : inside K (Function.update u i a) := by
  intro j
  by_cases h : j=i
  · subst j; simpa using ha
  · simpa [Function.update_of_ne h] using hu j

-- If two representations agree but have different digits in direction i,
-- their coordinate lines join into at least K+2 consecutive points.
private theorem small_coordinates {r K : ℕ} {A B : Set ℤ} {H : Fin r → ℤ}
    (hH : ∀ i, H i ≠ 0) (hf : NoProgression (K+2) A)
    (box : ∀ b ∈ B, ∀ u, inside K u → b+dot H u ∈ A)
    {x y : ℤ} (hx : x∈B) (hy : y∈B) {p q : Fin r → ℤ}
    (hp : inside K p) (hq : inside K q) (he : x+dot H p=y+dot H q) : p=q := by
  have oneSide {x y : ℤ} (hx : x∈B) (hy : y∈B) {p q : Fin r → ℤ}
      (hp : inside K p) (hq : inside K q) (he : x+dot H p=y+dot H q) (i : Fin r) :
      ¬ p i < q i := by
    intro less
    apply hH i
    apply hf (y+dot H q-q i*H i)
    intro j hj
    by_cases small : j ≤ K
    · have mem := box y hy _ (inside_update hq i
        (show (0:ℤ) ≤ j ∧ (j:ℤ) ≤ K by omega))
      rw [dot_update] at mem
      convert mem using 1
      ring
    · let t := p i+(j:ℤ)-q i
      have hpi := hp i
      have hqi := hq i
      have ht : 0≤t ∧ t≤K := by dsimp [t]; omega
      have mem := box x hx _ (inside_update hp i ht)
      rw [dot_update] at mem
      dsimp [t] at mem
      convert mem using 1
      linarith only [he]
  funext i
  exact le_antisymm (le_of_not_gt (oneSide hy hx hq hp he.symm i))
    (le_of_not_gt (oneSide hx hy hp hq he i))

/-- Enlarging all sides of the boxes by one preserves unique representation,
both inside a box and across different bases. -/
theorem enlarged_unique {r K : ℕ} (hK : 0<K) {A B : Set ℤ} {H : Fin r → ℤ}
    (hH : ∀ i, H i ≠ 0) (hf : NoProgression (K+2) A)
    (box : ∀ b ∈ B, ∀ u, inside K u → b+dot H u ∈ A)
    {x y : ℤ} (hx : x∈B) (hy : y∈B) {u v : Fin r → ℤ}
    (hu : inside ((K:ℤ)+1) u) (hv : inside ((K:ℤ)+1) v)
    (eqn : x+dot H u=y+dot H v) : x=y ∧ u=v := by
  let s := fun i => if v i<u i then (1:ℤ) else if u i<v i then -1 else 0
  let p := fun i => if u i<v i then (K:ℤ) else 0
  have line_in (j : ℤ) (hj : 0≤j ∧ j≤K) : inside K (fun i => p i+j*s i) := by
    intro i
    rcases lt_trichotomy (u i) (v i) with h|h|h
    · simp [p,s,h,not_lt.mpr h.le]; omega
    · simp [p,s,h]
    · simpa [p,s,h,not_lt.mpr h.le] using hj
  have extra_in : inside K (fun i => u i-v i+p i-s i) := by
    intro i
    have hui := hu i
    have hvi := hv i
    rcases lt_trichotomy (u i) (v i) with h|h|h
    · simp [p,s,h,not_lt.mpr h.le]; omega
    · simp [p,s,h]
    · simp [p,s,h,not_lt.mpr h.le]; omega
  have extra_eq :
      dot H (fun i => u i-v i+p i-s i) = dot H u-dot H v+dot H p-dot H s := by
    simp only [dot, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have zero : dot H s=0 := by
    apply hf (y+dot H p-dot H s)
    intro j hj
    cases j with
    | zero =>
      have mem := box x hx _ extra_in
      rw [extra_eq] at mem
      simp only [Nat.cast_zero, zero_mul, add_zero]
      convert mem using 1
      linarith only [eqn]
    | succ j =>
      have mem := box y hy _ (line_in j (by omega))
      rw [dot_line] at mem
      push_cast
      convert mem using 1
      ring
  have hp : inside K p := by simpa using line_in 0 (by omega)
  have hog := line_in 1 (by omega)
  have same : p=(fun i => p i+1*s i) := small_coordinates hH hf box hy hy hp hog
    (by rw [dot_line,zero]; ring)
  have uv : u=v := by
    funext i
    have hi := congrFun same i
    dsimp [s] at hi
    split_ifs at hi <;> omega
  exact ⟨by rw [uv] at eqn; omega, uv⟩

/-- Packing bound for all the specified translates. Set K=k-2 to read it
as k^r times the number of bases, bounded by N plus the box directions. -/
theorem packing_bound {r K N : ℕ} (hK : 0<K) (A B : Finset ℤ) (H : Fin r → ℕ)
    (hH : ∀ i, 0<H i) (hrange : A ⊆ Finset.Ico (0:ℤ) (N:ℤ))
    (hf : NoProgression (K+2) (A : Set ℤ))
    (box : ∀ b ∈ B, ∀ u : Fin r → ℤ, inside K u →
      b+dot (fun i => (H i:ℤ)) u ∈ A) :
    (K+2)^r * B.card ≤ N + ∑ i,H i := by
  classical
  let W := B ×ˢ (Finset.univ : Finset (Fin r → Fin (K+2)))
  let J : Fin r → ℤ := fun i => H i
  let f := fun q : ℤ × (Fin r → Fin (K+2)) => q.1 + dot J (fun i => (q.2 i).val)
  have inj : Set.InjOn f W := by
    rintro ⟨b,u⟩ hp ⟨c,v⟩ hq eqn
    have digit (w : Fin r → Fin (K+2)) : inside ((K:ℤ)+1) (fun i => (w i).val) := by
      intro i
      have := (w i).isLt
      change 0 ≤ ((w i).val : ℤ) ∧ ((w i).val : ℤ) ≤ (K : ℤ) + 1
      omega
    obtain ⟨hbc, huv⟩ := enlarged_unique (A:= (A : Set ℤ)) (B:= (B : Set ℤ)) (H:=J)
      hK (fun i => by dsimp [J]; have := hH i; omega) hf box
      (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1 (digit u) (digit v) eqn
    apply Prod.ext hbc
    funext i
    apply Fin.ext
    exact_mod_cast congrFun huv i
  have bounds : W.image f ⊆ Finset.Ico (0:ℤ) ((N:ℤ)+∑i,J i) := by
    rintro t ht
    obtain ⟨⟨b,u⟩,hp,rfl⟩ := Finset.mem_image.mp ht
    have hb := (Finset.mem_product.mp hp).1
    have bottom := Finset.mem_Ico.mp (hrange (box b hb (fun _ => 0) (by intro i; simp)))
    have top := Finset.mem_Ico.mp (hrange (box b hb (fun _ => K) (by intro i; simp)))
    have low : 0 ≤ dot J (fun i => (u i).val) := Finset.sum_nonneg
      (fun i _ => mul_nonneg (by positivity) (by dsimp [J]; positivity))
    have up : dot J (fun i => (u i).val) ≤ ((K:ℤ)+1)*∑i,J i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (by dsimp [J]; positivity)
      have := (u i).isLt
      change ((u i).val : ℤ) ≤ (K : ℤ) + 1
      omega
    simp [dot,← Finset.mul_sum] at bottom top
    apply Finset.mem_Ico.mpr
    change 0 ≤ b+dot J (fun i => (u i).val) ∧
      b+dot J (fun i => (u i).val) < (N:ℤ)+∑i,J i
    dsimp [J] at up ⊢
    constructor <;> linarith
  have hc := Finset.card_le_card bounds
  rw [Finset.card_image_of_injOn inj,Finset.card_product] at hc
  have cast_bound : ((N + ∑ i, H i : ℕ) : ℤ) = (N : ℤ) + ∑ i, J i := by simp [J]
  rw [← cast_bound] at hc
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Int.card_Ico,
    sub_zero, Int.toNat_natCast, Nat.mul_comm B.card] using hc

#print axioms enlarged_unique
#print axioms packing_bound
end ProgressionBoxPacking
