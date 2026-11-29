import Mathlib.Tactic

/-! The finite maximum principle for midpoint heights on abelian groups. The
strict inequality is only imposed when the two endpoints are distinct. -/
namespace TorusHeight

variable {G : Type*} [AddCommGroup G]

def Height (S : Finset G) (f : G → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y →
    2*f y ≤ f x+f z ∧ (x≠z → 2*f y < f x+f z)

/-- Doubling fibers have a single height, including when the group has 2-torsion. -/
theorem equal_height {S : Finset G} {f : G → ℝ} (hf : Height S f)
    {x y : G} (hx : x∈S) (hy : y∈S) (he : x+x=y+y) : f x=f y := by
  have h₁ := (hf x hx y hy x hx he).1
  have h₂ := (hf y hy x hx y hy he.symm).1
  linarith

/-- A nonempty family of doubling fibers cannot have a strict midpoint
witness inside the family for every fiber. T is allowed to omit members of
a fiber as long as the supplied witnesses belong to T. -/
theorem no_midpoint_core {S T : Finset G} {f : G → ℝ} (hf : Height S f)
    (sub : T ⊆ S) (nonempty : T.Nonempty)
    (core : ∀ t ∈ T, ∃ x∈T, ∃ y∈S, ∃ z∈T,
      y+y=t+t ∧ x+z=y+y ∧ x≠z) : False := by
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image f nonempty
  obtain ⟨x,hx,y,hy,z,hz,hyt,he,hne⟩ := core t ht
  have ey := equal_height hf hy (sub ht) hyt
  have loss := (hf x (sub hx) y hy z (sub hz) he).2 hne
  have mx := hmax x hx
  have mz := hmax z hz
  linarith

/-- On a finite group, reflection around a maximum-height point bounds the
size by one half of the group order plus one half of the doubling kernel. -/
theorem half_bound [Fintype G] [DecidableEq G] {S : Finset G} {f : G → ℝ} (hf : Height S f) :
    2*S.card ≤ Fintype.card G + (Finset.univ.filter (fun x : G => x+x=0)).card := by
  classical
  by_cases e : S.Nonempty
  · obtain ⟨y,hy,top⟩ := S.exists_max_image f e
    let R : Finset G := S.image (fun x => y+y-x)
    have rcard : R.card = S.card := Finset.card_image_of_injective _ (by
      intro x z h
      change y+y-x=y+y-z at h
      exact sub_right_inj.mp h)
    have symmetric (x : G) (hx : x∈S∩R) : x+x=y+y := by
      obtain ⟨xs,xr⟩ := Finset.mem_inter.mp hx
      obtain ⟨z,zs,eq⟩ := Finset.mem_image.mp xr
      have mid : x+z=y+y := by rw [← eq]; abel
      by_contra h
      have ne : x≠z := fun e => h (by simpa [e] using mid)
      have gap := (hf x xs y hy z zs mid).2 ne
      have mx := top x xs
      have mz := top z zs
      linarith
    have inter : (S∩R).card ≤ (Finset.univ.filter (fun x : G => x+x=0)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x-y)
      · intro x hx
        change x-y ∈ (Finset.univ.filter (fun a : G => a+a=0) : Finset G)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := symmetric x hx
        calc
          x-y+(x-y) = x+x-(y+y) := by abel
          _ = 0 := by rw [this, sub_self]
      · exact fun x _ z _ h => sub_left_inj.mp h
    have uni := Finset.card_le_univ (S∪R)
    have sum := Finset.card_union_add_card_inter S R
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp e]

#print axioms no_midpoint_core
#print axioms half_bound
end TorusHeight
