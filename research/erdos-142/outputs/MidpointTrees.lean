import Mathlib.Tactic

/-! Finite midpoint trees give a criterion for the existence of a bounded
height. The proof is purely order theoretic; no measurability is assumed. -/
namespace MidpointTrees

variable {α : Type*}

inductive Tree (α : Type*) where
  | leaf (x : α)
  | fork (y : α) (left right : Tree α)

def Tree.root : Tree α → α
  | .leaf x => x
  | .fork y _ _ => y

def Tree.valid (rel : α → α → α → Prop) : Tree α → Prop
  | .leaf _ => True
  | .fork y l r => rel l.root y r.root ∧ l.valid rel ∧ r.valid rel

noncomputable def Tree.energy (cost : α → α → ℝ) : Tree α → ℝ
  | .leaf _ => 0
  | .fork _ l r => (l.energy cost + r.energy cost + cost l.root r.root)/2

def energies (rel : α → α → α → Prop) (cost : α → α → ℝ) (x : α) : Set ℝ :=
  {v | ∃ t : Tree α, t.valid rel ∧ t.root = x ∧ t.energy cost = v}

private theorem zero_mem (rel : α → α → α → Prop) (cost : α → α → ℝ) (x : α) :
    0 ∈ energies rel cost x := ⟨.leaf x, trivial, rfl, rfl⟩

/-- A uniform budget for all finite trees is equivalent to a height with
that same oscillation budget and a midpoint gap dominating the cost. -/
theorem bounded_height_iff (rel : α → α → α → Prop) (cost : α → α → ℝ) (M : ℝ) :
    (∃ f : α → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ M) ∧
      ∀ x y z, rel x y z → 2*f y + cost x z ≤ f x + f z) ↔
    ∀ t : Tree α, t.valid rel → t.energy cost ≤ M := by
  constructor
  · rintro ⟨f, bounds, gap⟩
    have strong (t : Tree α) (h : t.valid rel) : t.energy cost ≤ M - f t.root := by
      induction t with
      | leaf x =>
        simpa only [Tree.energy, Tree.root, sub_nonneg] using (bounds x).2
      | fork y l r il ir =>
        obtain ⟨hrel, hl, hr⟩ := h
        have bl := il hl
        have br := ir hr
        have step := gap _ _ _ hrel
        change (l.energy cost+r.energy cost+cost l.root r.root)/2 ≤ M-f y
        linarith
    intro t h
    have b := strong t h
    have p := (bounds t.root).1
    linarith
  · intro budget
    let S := energies rel cost
    let g (x : α) := sSup (S x)
    have zero (x : α) : 0 ∈ S x := zero_mem rel cost x
    have ne (x : α) : (S x).Nonempty := ⟨0,zero x⟩
    have maxE (x : α) {e : ℝ} (h : e ∈ S x) : e ≤ M := by
      obtain ⟨t,ht,_,rfl⟩ := h
      exact budget t ht
    have bounded (x : α) : BddAbove (S x) := ⟨M,fun _ h => maxE x h⟩
    have step (x y z : α) (h : rel x y z) (a b : ℝ) (ha : a ∈ S x) (hb : b ∈ S z) :
        (a+b+cost x z)/2 ≤ g y := by
      apply le_csSup (bounded y)
      obtain ⟨l,hl,ex,ea⟩ := ha
      obtain ⟨r,hr,ez,eb⟩ := hb
      refine ⟨.fork y l r,⟨?_,hl,hr⟩,rfl,?_⟩
      · simpa [ex,ez] using h
      · simp [Tree.energy,ex,ez,ea,eb]
    refine ⟨fun x => M-g x, ?_, ?_⟩
    · intro x
      have high : g x ≤ M := csSup_le (ne x) (fun _ h => maxE x h)
      have low : 0 ≤ g x := le_csSup (bounded x) (zero x)
      exact ⟨by linarith,by linarith⟩
    · intro x y z h
      have total : g x ≤ 2*g y-g z-cost x z := by
        apply csSup_le (ne x)
        intro a ha
        have br : g z ≤ 2*g y-a-cost x z := by
          apply csSup_le (ne z)
          intro b hb
          have := step x y z h a b ha hb
          linarith
        linarith
      linarith

#print axioms bounded_height_iff

end MidpointTrees
