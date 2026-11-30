import FiniteHeightProduct

/-! Rank and exponentiate a finite real height to obtain bounded natural weights. -/
namespace FiniteHeightRounding
noncomputable section
variable {G : Type*}

def rank (D : Finset G) (h : G → ℝ) (x : G) : ℕ :=
  (D.filter (fun y => h y < h x)).card

private theorem strict_rank {D : Finset G} {h : G → ℝ} {x y : G}
    (hx : x ∈ D) (lt : h x < h y) : rank D h x < rank D h y := by
  classical
  apply Finset.card_lt_card
  refine lt_of_le_of_ne (fun z hz => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hz).1,lt_trans (Finset.mem_filter.mp hz).2 lt⟩) ?_
  intro eq
  have mem : x ∈ D.filter (fun z => h z<h y) := Finset.mem_filter.mpr ⟨hx,lt⟩
  rw [←eq] at mem
  exact (lt_irrefl _ (Finset.mem_filter.mp mem).2)

def weight (D : Finset G) (h : G → ℝ) (x : G) : ℕ := 2 ^ rank D h x

theorem weight_bounded (D : Finset G) (h : G → ℝ) (x : G) :
    weight D h x ≤ 2^D.card := by
  unfold weight rank
  exact Nat.pow_le_pow_right (by decide) (Finset.card_filter_le ..)

private theorem twice_le {D : Finset G} {h : G → ℝ} {x y : G}
    (hx : x ∈ D) (lt : h x < h y) : 2*weight D h x ≤ weight D h y := by
  have step := Nat.pow_le_pow_right (n:=2) (by decide)
    (show rank D h x + 1 ≤ rank D h y from strict_rank hx lt)
  simpa [weight,pow_succ,Nat.mul_comm] using step

variable [AddCommGroup G]

theorem strict_gain {D : Finset G} {h : G → ℝ}
    (gain : ∀ x∈D, ∀ y∈D, ∀ z∈D, x+z=y+y → x≠z → 2*h y < h x+h z)
    {x y z : G} (hx : x∈D) (hy : y∈D) (hz : z∈D) (row : x+z=y+y) (ne : x≠z) :
    2*weight D h y < weight D h x + weight D h z := by
  have upper := gain x hx y hy z hz row ne
  have both (u : G) : 0 < weight D h u := by unfold weight; positivity
  by_cases left : h y < h x
  · have lift := twice_le hy left
    have pos := both z
    omega
  · have lift := twice_le hy (y:=z) (by linarith)
    have pos := both x
    omega

theorem product_of_real_height {D : Finset G} {h : G → ℝ}
    (double : Function.Injective (fun x : G => x+x))
    (gain : ∀ x∈D, ∀ y∈D, ∀ z∈D, x+z=y+y → x≠z → 2*h y < h x+h z)
    (k : ℕ) : ∃ S : Finset (Fin k → G),
      ThreeAPFree (S : Set (Fin k → G)) ∧ D.card^k ≤ (k*2^D.card+1)*S.card := by
  obtain ⟨s,_,free,size⟩ := FiniteHeightProduct.exists_cap D (weight D h) (2^D.card)
    (fun x _ => weight_bounded D h x) double (fun _ hx _ hy _ hz row ne => strict_gain gain hx hy hz row ne) k
  exact ⟨_,free,size⟩

#print axioms strict_gain
#print axioms product_of_real_height
end
end FiniteHeightRounding

