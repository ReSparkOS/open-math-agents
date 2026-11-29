import Mathlib.Tactic

/-! An explicit nineteen-point block in the plane over F7. Each arithmetic
progression with distinct endpoints has a positive integral height gap.
Taking a height layer in each power gives a progression-free set. -/
namespace SevenTorusBlock

abbrev Point := ZMod 7 × ZMod 7

def point : Fin 19 → Point :=
  ![(0,0),(0,1),(1,0),(1,2),(1,3),(1,5),(2,1),(2,3),(2,5),(2,6),
    (4,0),(4,1),(4,5),(4,6),(5,0),(5,3),(5,5),(6,1),(6,3)]

def height : Fin 19 → ℕ := ![52,14,1,2,2,1,9,0,1,29,4,5,7,5,1,0,0,2,2]

private theorem height_le : ∀ i, height i ≤ 52 := by decide
private theorem point_inj : Function.Injective point := by
  change ∀ i j, point i = point j → i=j
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_on_block : ∀ i j k, point i + point k = point j + point j →
    2*height j ≤ height i+height k ∧ (i≠j → 2*height j < height i+height k) := by
  decide

def code {n : ℕ} (w : Fin n → Fin 19) : Fin (52*n+1) :=
  ⟨∑ i, height (w i), by
    have b := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n => 52)
      (fun i _ => height_le (w i))
    simpa [Nat.mul_comm, Nat.lt_succ_iff] using b⟩

/-- The power contains a genuinely progression-free layer of density at
least one out of `52*n+1` among the `19^n` words of the block. -/
theorem progression_free_power (n : ℕ) :
    ∃ A : Finset (Fin n → Point), 19^n ≤ (52*n+1)*A.card ∧
      ∀ x∈A, ∀ y∈A, ∀ z∈A, x+z=y+y → x=y := by
  classical
  let size (h : Fin (52*n+1)) := (Finset.univ.filter (fun w : Fin n → Fin 19 => code w = h)).card
  obtain ⟨h,_,best⟩ := Finset.exists_max_image Finset.univ size Finset.univ_nonempty
  let W := Finset.univ.filter (fun w : Fin n → Fin 19 => code w = h)
  let embed (w : Fin n → Fin 19) := point ∘ w
  have injective : Function.Injective embed := by
    intro x y eqn
    funext i
    exact point_inj (congrFun eqn i)
  refine ⟨W.image embed, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ injective]
    calc
      19^n = Fintype.card (Fin n → Fin 19) := by simp
      _ = ∑ t, size t := Finset.card_eq_sum_card_fiberwise (f:=code) (s:=Finset.univ)
        (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _t : Fin (52*n+1), size h := Finset.sum_le_sum best
      _ = (52*n+1)*W.card := by simp [W,size]
  · intro x hx y hy z hz eqn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have step (i : Fin n) := strict_on_block (u i) (v i) (w i) (congrFun eqn i)
    by_contra ne
    have muv : u ≠ v := fun e => ne (congrArg embed e)
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by simpa [funext_iff] using muv
    have strict : ∑ i, 2*height (v i) < ∑ i, (height (u i)+height (w i)) :=
      Finset.sum_lt_sum (fun i _ => (step i).1) ⟨i,Finset.mem_univ _,(step i).2 hi⟩
    have hu' := congrArg Fin.val (Finset.mem_filter.mp hu).2
    have hv' := congrArg Fin.val (Finset.mem_filter.mp hv).2
    have hw' := congrArg Fin.val (Finset.mem_filter.mp hw).2
    change ∑ i, height (u i) = h.val at hu'
    change ∑ i, height (v i) = h.val at hv'
    change ∑ i, height (w i) = h.val at hw'
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hu', hv', hw'] at strict
    omega

#print axioms strict_on_block
#print axioms progression_free_power
end SevenTorusBlock
