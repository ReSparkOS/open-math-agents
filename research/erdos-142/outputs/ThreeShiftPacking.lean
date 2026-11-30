import IncompleteCubeRecursion

/-! Specialization of locked-partner packing to three integer shifts
and the 13-site substitution for powers of five. -/
namespace ThreeShiftPacking
open IncompleteCubeRecursion BinaryBlockNeighbors RobustSaturatedOverlaps
open AlternatingCapPaths

def square (i j : ℤ) : Finset ℤ := {0,i,j,i+j}

private theorem square_bits {i j u : ℤ} :
    u∈square i j ↔ ∃ a b : Fin 2, u=(a:ℤ)*i+(b:ℤ)*j := by
  constructor
  · intro h
    simp only [square,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨0,0,by norm_num⟩
    · exact ⟨1,0,by norm_num⟩
    · exact ⟨0,1,by norm_num⟩
    · exact ⟨1,1,by norm_num⟩
  · rintro ⟨a,b,rfl⟩
    fin_cases a <;> fin_cases b <;> simp [square]

theorem square_fills (i j : ℤ) : fills (square i j:Set ℤ) := by
  have bits (a b c : Fin 2) : ∃ v w : Fin 2, 2*(v:ℤ)-w=(a:ℤ)+b-c := by decide +revert
  intro x hx y hy z hz
  obtain ⟨a,b,rfl⟩ := square_bits.mp hx
  obtain ⟨c,d,rfl⟩ := square_bits.mp hy
  obtain ⟨e,f,rfl⟩ := square_bits.mp hz
  obtain ⟨p,r,ep⟩ := bits a c e
  obtain ⟨q,s,eq⟩ := bits b d f
  refine ⟨_,square_bits.mpr ⟨p,q,rfl⟩,_,square_bits.mpr ⟨r,s,rfl⟩,?_⟩
  linear_combination i*ep+j*eq

private theorem square_card {i j : ℤ} (ip : 0 < i) (jp : 0 < j) (ne : i≠j) :
    (square i j).card=4 := by
  have eq : square i j=corners 0 i j := by simp [square,corners,four]
  rw [eq]
  exact corners_card ip jp ne

private theorem site {A : Finset ℤ} {i j t u : ℤ} (ht : t∈lower (lower A i) j)
    (hu : u∈square i j) : t+u∈A := by
  obtain ⟨⟨t0,t1⟩,t2,t3⟩ := (show (t∈A ∧ t+i∈A) ∧ (t+j∈A ∧ t+j+i∈A) by simpa using ht)
  simp only [square,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · simpa using t0
  · exact t1
  · exact t2
  · convert t3 using 1; ring

theorem three_shift {A : Finset ℤ} (free : ThreeAPFree (A:Set ℤ)) {i j k : ℤ}
    (ip : 0 < i) (jp : 0 < j) (kp : 0 < k) (ne : i≠j)
    (apart : ∀ u∈square i j, ∀ v∈square i j, u+k≠v) :
    A.card≤8*(lower (lower (lower A i) j) k).card+2*(missing A k).card+
      4*((missing A i).card+(missing A j).card) := by
  let Q := square i j
  let T := lower (lower A i) j
  have tfree : ThreeAPFree (T:Set ℤ) := lower_free (lower_free free i) j
  have two := two_shift free ip jp ne
  change A.card≤4*T.card+2*((missing A i).card+(missing A j).card) at two
  have size : Q.card=4 := square_card ip jp ne
  have inside : whole T Q⊆A := by
    intro x hx
    obtain ⟨t,ht,xt⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨u,hu,e⟩ := mem_part.mp xt
    exact e ▸ site ht hu
  have sep := separated_of_fills free (square_fills i j) inside (by simp [square])
    (by intro u h; simp only [square,Finset.mem_insert,Finset.mem_singleton] at h; omega)
  by_cases hn : T.Nonempty
  · obtain ⟨t,ht⟩ := hn
    have qfree : ThreeAPFree (Q:Set ℤ) := by
      intro x hx y hy z hz row
      have h := free (site ht hx) (site ht hy) (site ht hz)
        (show (t+x)+(t+z)=(t+y)+(t+y) by omega)
      omega
    have bound := recursion kp free tfree qfree (square_fills i j) sep inside apart
    have c := Finset.card_sdiff_of_subset inside
    have b := Finset.card_le_card inside
    rw [card_whole sep,size] at c b
    rw [size] at bound
    change A.card≤8*(lower T k).card+2*(missing A k).card+
      4*((missing A i).card+(missing A j).card)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn] at two
    simp at two
    omega

/-- For any positive scale the sum of the three overlap counts has an absolute
deficit when the set is close to the Roth maximum in the containing interval. -/
theorem near_sum {A : Finset ℤ} {N : ℕ} (free : ThreeAPFree (A:Set ℤ))
    (box : ∀ z∈A, 0≤z ∧ z<N) {d : ℤ} (dp : 0 < d) :
    260*((lower A d).card+(lower A (5*d)).card+(lower A (25*d)).card) ≤
      351*A.card+24*rothNumberNat N := by
  have h1 := ThreeShiftPacking.three_shift free (i:=d) (j:=5*d) (k:=25*d)
    dp (by omega) (by omega) (by omega) (by
      intro u hu v hv; simp only [square,Finset.mem_insert,Finset.mem_singleton] at hu hv; omega)
  have h2 := ThreeShiftPacking.three_shift free (i:=d) (j:=25*d) (k:=5*d)
    dp (by omega) (by omega) (by omega) (by
      intro u hu v hv; simp only [square,Finset.mem_insert,Finset.mem_singleton] at hu hv; omega)
  have h3 := ThreeShiftPacking.three_shift free (i:=5*d) (j:=25*d) (k:=d)
    (by omega) (by omega) dp (by omega) (by
      intro u hu v hv; simp only [square,Finset.mem_insert,Finset.mem_singleton] at hu hv; omega)
  rw [lower_comm (lower A d) (25*d) (5*d)] at h2
  rw [lower_comm (lower A (5*d)) (25*d) d,lower_comm A (5*d) d] at h3
  have cube := replace_all_cubes free box dp
  unfold centers5 at cube
  have c1 := count_missing free dp
  have c2 := count_missing free (d:=5*d) (by omega)
  have c3 := count_missing free (d:=25*d) (by omega)
  omega

theorem near_min {A : Finset ℤ} {N : ℕ} (free : ThreeAPFree (A:Set ℤ))
    (box : ∀ z∈A, 0≤z ∧ z<N) {d : ℤ} (dp : 0 < d) :
    260*min (lower A d).card (min (lower A (5*d)).card (lower A (25*d)).card) ≤
      117*A.card+8*rothNumberNat N := by
  have s := near_sum free box dp
  omega

/-- For every genuine largest cap in an ordinary integer interval, one of the
three directions has overlap at most 25/52 of its cardinality. -/
theorem maximizer_overlap {A : Finset ℤ} {N : ℕ} (free : ThreeAPFree (A:Set ℤ))
    (box : ∀ z∈A, 0≤z ∧ z<N) (extreme : A.card=rothNumberNat N) {d : ℤ} (dp : 0 < d) :
    52*min (lower A d).card (min (lower A (5*d)).card (lower A (25*d)).card) ≤
      25*A.card := by
  have h := near_min free box dp
  rw [←extreme] at h
  omega

#print axioms three_shift
#print axioms near_sum
#print axioms near_min
#print axioms maximizer_overlap
end ThreeShiftPacking
