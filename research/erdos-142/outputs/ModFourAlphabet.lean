import Mathlib.Tactic

/-! A height-admissible 82-letter alphabet for powers of (Z/4)^4.
The progression-free conclusion excludes every triple with distinct endpoints,
as required for proper progressions in groups of even exponent. -/
namespace ModFourAlphabet
abbrev Point := ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4

private def letters : Array Point := #[
    (0,0,0,0), (2,0,0,0), (0,2,0,0), (2,2,0,0), (0,0,2,0), (2,0,2,0),
    (0,2,2,0), (2,2,2,0), (0,0,0,2), (2,0,0,2), (0,2,0,2), (2,2,0,2),
    (0,0,2,2), (2,0,2,2), (0,2,2,2), (2,2,2,2), (1,0,0,0), (3,2,0,0),
    (1,0,2,0), (1,2,2,0), (1,0,0,2), (1,2,0,2), (1,0,2,2), (1,2,2,2),
    (0,1,0,0), (2,1,0,0), (0,3,2,0), (2,3,2,0), (0,1,0,2), (2,1,0,2),
    (0,1,2,2), (2,1,2,2), (1,1,0,0), (3,1,2,0), (1,3,0,2), (3,3,2,2),
    (0,0,1,0), (2,0,1,0), (0,2,1,0), (2,2,1,0), (0,0,3,2), (2,0,3,2),
    (0,2,3,2), (2,2,3,2), (1,0,1,0), (3,2,1,0), (1,0,3,2), (3,2,3,2),
    (0,1,1,0), (2,1,1,0), (0,1,3,2), (2,1,3,2), (1,1,1,0), (1,3,3,2),
    (0,0,0,1), (2,0,0,1), (0,2,0,1), (2,2,0,1), (0,0,2,1), (2,0,2,1),
    (0,2,2,1), (2,2,2,1), (1,0,0,1), (1,2,0,1), (3,0,2,1), (3,2,2,1),
    (0,1,0,1), (2,1,0,1), (0,3,2,1), (2,3,2,1), (1,1,0,1), (3,3,2,1),
    (0,0,1,1), (0,2,1,1), (1,0,1,1), (3,2,1,1), (0,1,1,1), (1,1,1,1),
    (3,1,1,1), (1,3,1,1), (1,1,3,1), (1,1,1,3)]

def point (i : Fin 82) : Point := letters[i.val]?.getD 0

private def labels : Array ℕ := #[
    15, 14, 15, 16, 13, 9, 13, 16, 15, 16, 15, 14, 16, 16, 16, 16,
    12, 8, 12, 16, 7, 6, 7, 16, 12, 16, 12, 8, 16, 16, 16, 16,
    15, 14, 15, 16, 16, 16, 16, 9, 15, 14, 15, 16, 13, 16, 13, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    11, 5, 11, 16, 4, 3, 4, 16, 11, 5, 11, 16, 16, 16, 16, 16,
    2, 1, 16, 16, 0, 10, 16, 10, 2, 16, 16, 1, 16, 10, 16, 16,
    11, 16, 11, 5, 16, 16, 16, 16, 11, 16, 11, 5, 4, 16, 4, 3,
    16, 16, 16, 16, 16, 10, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    15, 14, 15, 16, 13, 16, 13, 16, 15, 14, 15, 16, 16, 9, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    15, 14, 15, 16, 13, 16, 13, 16, 15, 14, 15, 16, 16, 16, 16, 9,
    12, 8, 12, 16, 7, 16, 7, 16, 12, 16, 12, 8, 16, 6, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 10, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]

def label (x : Point) : ℕ :=
  let key := x.1.val + 4*x.2.1.val + 16*x.2.2.1.val + 64*x.2.2.2.val
  labels[key]?.getD 16

def height (i : Fin 82) : ℕ := label (point i)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem height_le : ∀ i, height i ≤ 15 := by decide
private theorem point_inj : Function.Injective point := by
  change ∀ i j, point i = point j → i=j
  decide

/-- A reflected endpoint is uniquely determined by a letter and a centre.
The sentinel 16 identifies points outside the alphabet. -/
private theorem pair_check : ∀ i j, let z := point j + point j - point i
    label z ≤ 15 → 2*height j ≤ height i + label z ∧
      (point i ≠ z → 2*height j < height i + label z) := by decide

theorem strict_on_block (i j k : Fin 82) (he : point i + point k = point j + point j) :
    2*height j ≤ height i+height k ∧ (i≠k → 2*height j < height i+height k) := by
  have eqn : point j + point j - point i = point k := by rw [← he]; abel
  have pr := pair_check i j
  dsimp only at pr
  rw [eqn] at pr
  obtain ⟨a,b⟩ := pr (height_le k)
  exact ⟨a, fun h => b (fun e => h (point_inj e))⟩
def code {n : ℕ} (w : Fin n → Fin 82) : Fin (15*n+1) :=
  ⟨∑ i, height (w i), by
    have b := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n => 15)
      (fun i _ => height_le (w i))
    simpa [Nat.mul_comm, Nat.lt_succ_iff] using b⟩

/-- The power contains a genuinely progression-free layer of density at
least one out of `15*n+1` among the `82^n` words of the block. -/
theorem progression_free_power (n : ℕ) :
    ∃ A : Finset (Fin n → Point), 82^n ≤ (15*n+1)*A.card ∧
      ∀ x∈A, ∀ y∈A, ∀ z∈A, x+z=y+y → x=z := by
  classical
  let size (h : Fin (15*n+1)) := (Finset.univ.filter (fun w : Fin n → Fin 82 => code w = h)).card
  obtain ⟨h,_,best⟩ := Finset.exists_max_image Finset.univ size Finset.univ_nonempty
  let W := Finset.univ.filter (fun w : Fin n → Fin 82 => code w = h)
  let embed (w : Fin n → Fin 82) := point ∘ w
  have injective : Function.Injective embed := by
    intro x y eqn
    funext i
    exact point_inj (congrFun eqn i)
  refine ⟨W.image embed, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ injective]
    calc
      82^n = Fintype.card (Fin n → Fin 82) := by simp
      _ = ∑ t, size t := Finset.card_eq_sum_card_fiberwise (f:=code) (s:=Finset.univ)
        (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _t : Fin (15*n+1), size h := Finset.sum_le_sum best
      _ = (15*n+1)*W.card := by simp [W,size]
  · intro x hx y hy z hz eqn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have step (i : Fin n) := strict_on_block (u i) (v i) (w i) (congrFun eqn i)
    by_contra ne
    have muw : u ≠ w := fun e => ne (congrArg embed e)
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ w i := by simpa [funext_iff] using muw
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
end ModFourAlphabet

