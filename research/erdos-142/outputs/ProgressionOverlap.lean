import Mathlib.Tactic

/-!
# The exact overlap when enlarging runs along a single step

For n consecutive sites along a step, take every start of such a run in A.
Assign each start its n+1 consecutive positions, extending the run by one.
The total overlap equals n times the number of runs of length n+1 in A.
-/
namespace ProgressionOverlap

def starts (A : Finset ℕ) (h n : ℕ) : Finset ℕ :=
  A.filter (fun b => ∀ j < n, b+j*h ∈ A)

private theorem at_step {A : Finset ℕ} {b h n : ℕ} (hb : b ∈ starts A h n)
    {j : ℕ} (hj : j<n) : b+j*h ∈ A := (Finset.mem_filter.mp hb).2 j hj

private theorem of_steps {A : Finset ℕ} {b h n : ℕ} (hn : 0<n)
    (hb : ∀ j < n, b+j*h ∈ A) : b ∈ starts A h n :=
  Finset.mem_filter.mpr ⟨by simpa using hb 0 hn,hb⟩

def shift (B : Finset ℕ) (s : ℕ) := B.image (fun b => b+s)

private theorem shift_card (B : Finset ℕ) (s : ℕ) : (shift B s).card=B.card :=
  Finset.card_image_of_injOn (fun _ _ _ _ eqn => Nat.add_right_cancel eqn)

def enlarged (B : Finset ℕ) (h : ℕ) : ℕ → Finset ℕ
  | 0 => B
  | j+1 => enlarged B h j ∪ shift B ((j+1)*h)

private theorem enlarged_mem {B : Finset ℕ} {h j x : ℕ} :
    x ∈ enlarged B h j ↔ ∃ i ≤ j, ∃ b ∈ B, b+i*h=x := by
  induction j with
  | zero => simp [enlarged]
  | succ j ih =>
    rw [enlarged,Finset.mem_union,ih]
    constructor
    · rintro (⟨i,hi,b,hb,eqn⟩|hx)
      · exact ⟨i,by omega,b,hb,eqn⟩
      · obtain ⟨b,hb,eqn⟩ := Finset.mem_image.mp hx
        exact ⟨j+1,by omega,b,hb,eqn⟩
    · rintro ⟨i,hi,b,hb,eqn⟩
      rcases Nat.lt_or_eq_of_le hi with lt|rfl
      · exact Or.inl ⟨i,by omega,b,hb,eqn⟩
      · exact Or.inr (Finset.mem_image.mpr ⟨b,hb,eqn⟩)

private theorem intersection (A : Finset ℕ) (h n i : ℕ) (hi : i<n) :
    enlarged (starts A h n) h i ∩ shift (starts A h n) ((i+1)*h) =
      shift (starts A h (n+1)) ((i+1)*h) := by
  ext x
  constructor
  · intro hx
    obtain ⟨old,new⟩ := Finset.mem_inter.mp hx
    obtain ⟨j,hj,c,hc,ec⟩ := enlarged_mem.mp old
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp new
    have hn : i+1 ≤ n+j := by omega
    let q := n+j-(i+1)
    have eqi : q+(i+1)=n+j := Nat.sub_add_cancel hn
    have ltq : q<n := by omega
    have last := at_step hc ltq
    have val : c+q*h=b+n*h := by
      have mult := congrArg (fun a => a*h) eqi
      change (q+(i+1))*h=(n+j)*h at mult
      change b+(i+1)*h=x at eb
      nlinarith only [mult,ec,eb]
    rw [val] at last
    refine Finset.mem_image.mpr ⟨b,of_steps (by omega) ?_,eb⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (show j ≤ n by omega) with lt|rfl
    · exact at_step hb lt
    · exact last
  · intro hx
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hx
    have first : b ∈ starts A h n := of_steps (by omega) (fun j hj => at_step hb (by omega))
    have second : b+h ∈ starts A h n := by
      apply of_steps (by omega)
      intro j hj
      have step := at_step hb (show j+1<n+1 by omega)
      convert step using 1
      ring
    apply Finset.mem_inter.mpr
    refine ⟨enlarged_mem.mpr ⟨i,by omega,b+h,second,?_⟩,Finset.mem_image.mpr ⟨b,first,eb⟩⟩
    change b+(i+1)*h=x at eb
    linarith only [eb]

private theorem count_prefix (A : Finset ℕ) (h n j : ℕ) (hj : j ≤ n) :
    (enlarged (starts A h n) h j).card + j*(starts A h (n+1)).card =
      (j+1)*(starts A h n).card := by
  induction j with
  | zero => simp [enlarged]
  | succ j ih =>
    have prev := ih (by omega)
    have counts := Finset.card_union_add_card_inter
      (enlarged (starts A h n) h j) (shift (starts A h n) ((j+1)*h))
    rw [intersection A h n j (by omega),shift_card,shift_card] at counts
    change (enlarged (starts A h n) h (j+1)).card + _ = _ at counts
    linarith only [counts,prev]

/-- Whole-interval counts drop the exact cardinality of this union. Keeping
it recovers the number of (n+1)-term progressions, with their step fixed. -/
theorem overlap_identity (A : Finset ℕ) (h n : ℕ) :
    (enlarged (starts A h n) h n).card + n*(starts A h (n+1)).card =
      (n+1)*(starts A h n).card :=
  count_prefix A h n n le_rfl

#print axioms overlap_identity
end ProgressionOverlap
