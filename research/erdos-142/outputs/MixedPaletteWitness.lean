import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Concrete full progression-free graphs, checked directly in their cyclic groups. -/
namespace MixedPaletteWitness

def graph {G H : Type*} (f : G → H) : Set (G × H) :=
  Set.range fun x => (x, f x)

private theorem graph_free_of_rows {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G → H)
    (rows : ∀ x y, f x + f (y+y-x) = f y + f y → x=y) :
    ThreeAPFree (graph f) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ heq
  have hx : x+z=y+y := congrArg Prod.fst heq
  have hy : f x+f z=f y+f y := congrArg Prod.snd heq
  have hz : z=y+y-x := by rw [← hx]; abel
  rw [hz] at hy
  rw [rows x y hy]

def f35 (x : ZMod 35) : ZMod 11 :=
  (match x.val % 5 with | 1 => 5 | 3 => 7 | 4 => 7 | _ => 0) +
  8 * (match x.val % 7 with | 1 => 1 | 3 => 1 | 4 => 1 | 5 => -1 | _ => 0)

def f17 (x : ZMod 17) : ZMod 5 :=
  ([0,1,4,3,1,3,2,2,4,4,2,2,3,1,3,4,1] : List (ZMod 5))[x.val]?.getD 0

set_option maxHeartbeats 2000000 in
theorem graph35_threeAPFree : ThreeAPFree (graph f35) := by
  apply graph_free_of_rows
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem graph17_threeAPFree : ThreeAPFree (graph f17) := by
  apply graph_free_of_rows
  decide +kernel

/-- The seventeen values realize the quartic character with generator 3. -/
theorem quarticCharacter_table : f17 0=0 ∧
    ∀ k : Fin 16, f17 ((3:ZMod 17)^k.val)=(3:ZMod 5)^k.val := by
  decide +kernel

/-- The labels 8, 0, 3 form a nonconstant arithmetic progression modulo 11. -/
theorem range35_has_progression : ¬ ThreeAPFree (Set.range f35) := by
  intro free
  have m : f35 15 + f35 5 = f35 0 + f35 0 := by decide +kernel
  have eq := free (Set.mem_range_self (15 : ZMod 35)) (Set.mem_range_self (0 : ZMod 35))
    (Set.mem_range_self (5 : ZMod 35)) m
  exact (by decide +kernel : f35 15 ≠ f35 0) eq

theorem graph35_card :
    ((Finset.univ : Finset (ZMod 35)).image fun x => (x,f35 x)).card=35 := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

/-- A second full graph on the cyclic group of order 35, using only five labels. -/
def f35five (x : ZMod 35) : ZMod 11 :=
  ([1,2,2,5,0,5,0,4,5,5,1,1,0,4,0,4,5,5,1,1,5,4,5,0,4,2,4,0,0,1,4,1,4,2,1] :
    List (ZMod 11))[x.val]?.getD 0

set_option maxHeartbeats 2000000 in
theorem graph35five_threeAPFree : ThreeAPFree (graph f35five) := by
  apply graph_free_of_rows
  decide +kernel

def fiveLabels : Finset (ZMod 11) := {0,1,2,4,5}

theorem range35five : Set.range f35five = (fiveLabels : Set (ZMod 11)) := by
  have h : ∀ y : ZMod 11, (∃ x : ZMod 35, f35five x=y) ↔ y∈fiveLabels := by
    decide +kernel
  exact Set.ext h

theorem range35five_card : (Set.range f35five).ncard = 5 := by
  rw [range35five,Set.ncard_coe_finset]
  decide +kernel

/-- The three actual labels 0, 1, 2 occur at inputs 4, 0, 1. -/
theorem range35five_has_progression : ¬ThreeAPFree (Set.range f35five) := by
  intro free
  have row : f35five 4+f35five 1=f35five 0+f35five 0 := by decide +kernel
  have eq := free (Set.mem_range_self (4 : ZMod 35)) (Set.mem_range_self (0 : ZMod 35))
    (Set.mem_range_self (1 : ZMod 35)) row
  exact (by decide +kernel : f35five 4≠f35five 0) eq

#print axioms graph35_threeAPFree
#print axioms graph17_threeAPFree
#print axioms quarticCharacter_table
#print axioms range35_has_progression
#print axioms graph35_card
#print axioms graph35five_threeAPFree
#print axioms range35five
#print axioms range35five_card
#print axioms range35five_has_progression
end MixedPaletteWitness
