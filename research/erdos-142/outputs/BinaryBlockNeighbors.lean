import SaturatedCubePacking
import Mathlib.Tactic

/-! A shift edge joining two disjoint full binary cubes cannot continue
outside that pair. This is the local geometry behind incomplete-cube packing. -/
namespace BinaryBlockNeighbors
open SaturatedCubePacking (value)

def binaryCube {s : ℕ} (d : Fin s → ℤ) : Set ℤ := Set.range (value (n:=2) d)

def fills (Q : Set ℤ) : Prop :=
  ∀ ⦃u⦄, u∈Q → ∀ ⦃v⦄, v∈Q → ∀ ⦃w⦄, w∈Q →
    ∃ a∈Q, ∃ b∈Q, 2*a-b=u+v-w

private theorem bits (u v w : Fin 2) :
    ∃ a b : Fin 2, 2*(a:ℤ)-b=(u:ℤ)+v-w := by decide +revert

theorem cube_fills {s : ℕ} (d : Fin s → ℤ) : fills (binaryCube d) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
  choose a b rep using fun i => bits (u i) (v i) (w i)
  refine ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,?_⟩
  unfold value
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination d i*(rep i)

def block (t : ℤ) (Q : Set ℤ) : Set ℤ := {x | ∃ q∈Q, x=t+q}

/-- One occupied upward k-edge locks every site of the first block. Every
upward neighbor belongs to the partner block, and no downward neighbor exists.
Neither conclusion assumes the partner site already lies in a full block. -/
theorem locked {A Q : Set ℤ} {t t' k : ℤ} (free : ThreeAPFree A) (hull : fills Q)
    (left : block t Q⊆A) (right : block t' Q⊆A)
    (dis : Disjoint (block t Q) (block t' Q))
    (link : ∃ x∈Q, ∃ y∈Q, t+x+k=t'+y) :
    ∀ u∈Q, (t+u+k∈A → t+u+k∈block t' Q) ∧ t+u-k∉A := by
  obtain ⟨x,hx,y,hy,edge⟩ := link
  intro u hu
  constructor
  · intro neigh
    obtain ⟨a,ha,b,hb,rep⟩ := hull hu hy hx
    have ab := free (right ⟨b,hb,rfl⟩) (right ⟨a,ha,rfl⟩) neigh
      (show (t'+b)+(t+u+k)=(t'+a)+(t'+a) by omega)
    exact ⟨a,ha,by omega⟩
  · intro neigh
    obtain ⟨a,ha,b,hb,rep⟩ := hull hu hx hy
    have bad := free (right ⟨b,hb,rfl⟩) (left ⟨a,ha,rfl⟩) neigh
      (show (t'+b)+(t+u-k)=(t+a)+(t+a) by omega)
    exact Set.disjoint_left.mp dis (show t+a∈block t Q from ⟨a,ha,rfl⟩)
      (show t+a∈block t' Q from ⟨b,hb,bad.symm⟩)

/-- No more than half the sites in a nontrivially displaced partner can be
paired, irrespective of the cardinality or precise shape of the base set. -/
theorem displaced_half {Q : Finset ℤ} (free : ThreeAPFree (Q:Set ℤ)) {w : ℤ} (nz : w≠0) :
    2*(Q.filter (fun u => u+w∈Q)).card≤Q.card := by
  let L := Q.filter (fun u => u+w∈Q)
  let R := L.image (fun u => u+w)
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro u hl hr
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hr
    obtain ⟨uQ,uw⟩ := Finset.mem_filter.mp hl
    obtain ⟨xQ,_⟩ := Finset.mem_filter.mp hx
    have bad := free xQ uQ uw (show x+(u+w)=u+u by omega)
    omega
  have sub : L∪R⊆Q := by
    intro u hu
    rcases Finset.mem_union.mp hu with l|r
    · exact (Finset.mem_filter.mp l).1
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp r
      exact (Finset.mem_filter.mp hx).2
  have eq : R.card=L.card := Finset.card_image_of_injective _ (fun x y h => by omega)
  have sz := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,eq] at sz
  change 2*L.card ≤ Q.card
  omega

#print axioms cube_fills
#print axioms locked
#print axioms displaced_half
end BinaryBlockNeighbors
