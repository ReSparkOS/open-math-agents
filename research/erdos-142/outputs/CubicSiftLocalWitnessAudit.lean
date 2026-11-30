import CubicSiftCyclicTransportAudit
import CubicSiftCrtWitnessAudit

/-! Successful independent endpoints in a subgroup and a translated coset.
The high level is the ambient normalized correlation at three times the
within-subgroup level. All counts include the diagonal. -/

namespace CubicSiftLocalWitnessAudit
open scoped BigOperators Classical
open CubicSiftLocalAudit CubicSiftEndpointCostAudit CubicSiftCyclicTransportAudit
noncomputable section

variable {G : Type*} [Fintype G] [AddCommGroup G]

def highShifts {H : Type*} [Fintype H] [AddCommGroup H] (A : Finset H) : Finset H :=
  Finset.univ.filter fun t => 3*level ≤ R A t

theorem high_fiber (E : Finset G) : highShifts (fiber E) = fiber (shifts E) := by
  ext ⟨x,i⟩
  by_cases h : i=0
  · subst i; simp [highShifts,shifts,zero_tag_correlation]
  · have hlevel : 0 < (3:ℝ)*level := by norm_num [level]
    simp [highShifts,other_tag_correlation E x h,h,hlevel.not_ge]

omit [AddCommGroup G] in
private theorem represented (P : Finset (G × ZMod 3)) (j : ZMod 3)
    (hp : P ⊆ (Finset.univ : Finset G) ×ˢ {j}) :
    P = P.image Prod.fst ×ˢ {j} := by
  classical
  ext ⟨x,i⟩
  constructor
  · intro h
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(x,i),h,rfl⟩,(Finset.mem_product.mp (hp h)).2⟩
  · intro h
    obtain ⟨hm,hj⟩ := Finset.mem_product.mp h
    obtain ⟨⟨y,k⟩,hy,hx⟩ := Finset.mem_image.mp hm
    have hk := (Finset.mem_product.mp (hp hy)).2
    simp only [Finset.mem_singleton] at hj hk
    change y=x at hx
    simpa only [hx,hk,hj] using hy

private theorem success_tags (E A B : Finset G) (j : ZMod 3) :
    success (fiber A) (B ×ˢ {j}) (highShifts (fiber E)) =
      if j=0 then success A B (shifts E) else 0 := by
  classical
  rw [high_fiber]
  have term (x : G) (i : ZMod 3) (y : G) (k : ZMod 3) :
      (if (x,i)-(y,k) ∈ fiber (shifts E) then
        weight (fiber A) (x,i)*weight (B ×ˢ {j}) (y,k) else 0) =
        if i=0 then (if k=j then (if j=0 then
          (if x-y ∈ shifts E then weight A x*weight B y else 0) else 0) else 0) else 0 := by
    by_cases hi : i=0 <;> by_cases hk : k=j <;> by_cases hj : j=0 <;>
      simp [uniform_point,Prod.mk_sub_mk,hi,hk,hj] <;> aesop
  simp only [success,Fintype.sum_prod_type]
  simp_rw [term]
  by_cases h : j=0 <;> simp [h,Finset.sum_ite_irrel]

theorem local_rows {C : ℝ} {E : Finset G} (hw : Witness C E) :
    (rows (fiber E):ℝ) < (density E)^3 * (Fintype.card G:ℝ)^2 / 4 := by
  rw [ordered_progressions_preserved]
  have hg : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have h := (div_lt_iff₀ (sq_pos_of_pos hg)).mp hw.2.1
  linarith only [h]

theorem local_endpoints {C : ℝ} {E : Finset G} (hw : Witness C E)
    (P T : Finset (G × ZMod 3)) (j : ZMod 3)
    (hp : P ⊆ fiber (Finset.univ : Finset G))
    (ht : T ⊆ (Finset.univ : Finset G) ×ˢ {j}) (hP : P.Nonempty) (hT : T.Nonempty)
    (hs : 1-1/(2:ℝ)^12 ≤ success P T (highShifts (fiber E))) :
    j=0 ∧ C*(1+Real.log (1/density E))^3 <
      Real.log (2*((Fintype.card G:ℝ)/P.card)) * Real.log (2*((Fintype.card G:ℝ)/T.card)) := by
  classical
  let A := P.image Prod.fst
  let B := T.image Prod.fst
  have p_eq : P = fiber A := represented P 0 hp
  have t_eq : T = B ×ˢ {j} := represented T j ht
  have hA : A.Nonempty := hP.image _
  have hB : B.Nonempty := hT.image _
  have rs := success_tags E A B j
  rw [←p_eq,←t_eq] at rs
  rw [rs] at hs
  by_cases hj : j=0
  · rw [if_pos hj] at hs
    have cc := hw.2.2 A B hA hB hs
    rw [endpointCost_eq A hA,endpointCost_eq B hB] at cc
    have pa : P.card=A.card := (congrArg Finset.card p_eq).trans (card_fiber _)
    have tb : T.card=B.card := by rw [t_eq]; simp
    exact ⟨hj,by rwa [pa,tb]⟩
  · rw [if_neg hj] at hs
    norm_num at hs

theorem local_witness {C : ℝ} {E : Finset G} (hw : Witness C E) :
    (rows (fiber E):ℝ) < (density E)^3 * (Fintype.card G:ℝ)^2 / 4 ∧
    ∀ (P T : Finset (G × ZMod 3)) (j : ZMod 3),
      P ⊆ fiber (Finset.univ : Finset G) → T ⊆ (Finset.univ : Finset G) ×ˢ {j} →
      P.Nonempty → T.Nonempty → 1-1/(2:ℝ)^12 ≤ success P T (highShifts (fiber E)) →
      j=0 ∧ C*(1+Real.log (1/density E))^3 <
        Real.log (2*((Fintype.card G:ℝ)/P.card))*Real.log (2*((Fintype.card G:ℝ)/T.card)) :=
  ⟨local_rows hw,local_endpoints hw⟩

private theorem high_success_image {H K : Type*} [Fintype H] [Fintype K]
    [AddCommGroup H] [AddCommGroup K] (e : H ≃+ K) (E A B : Finset H) :
    success (image e A) (image e B) (highShifts (image e E)) = success A B (highShifts E) := by
  unfold success
  simp only [Fintype.sum_prod_type]
  rw [← sum_image e]; apply Finset.sum_congr rfl; intro x _
  rw [← sum_image e]
  simp only [highShifts,Finset.mem_filter,Finset.mem_univ,true_and,←map_sub,correlation_image,weight_image]

/-- All sets, correlations and counts on the left of this statement are in H,
including its arbitrary test endpoints. The trace E is expressed in G. -/
def LocalOn {H : Type*} [Fintype H] [AddCommGroup H] (C : ℝ)
    (E : Finset G) (e : H ≃+ G × ZMod 3) : Prop :=
  let A := image e.symm (fiber E)
  (rows A : ℝ) < (density E)^3*(Fintype.card G:ℝ)^2/4 ∧
    ∀ (P T : Finset H) (j : ZMod 3),
      P ⊆ image e.symm (fiber (Finset.univ : Finset G)) →
      T ⊆ image e.symm ((Finset.univ : Finset G) ×ˢ {j}) →
      P.Nonempty → T.Nonempty → 1-1/(2:ℝ)^12 ≤ success P T (highShifts A) →
      j=0 ∧ C*(1+Real.log (1/density E))^3 <
        Real.log (2*((Fintype.card G:ℝ)/P.card))*Real.log (2*((Fintype.card G:ℝ)/T.card))

theorem local_on_equiv {H : Type*} [Fintype H] [AddCommGroup H] (e : H ≃+ G × ZMod 3)
    {C : ℝ} {E : Finset G} (hw : Witness C E) : LocalOn C E e := by
  refine ⟨?_,?_⟩
  · rw [rows_image]; exact local_rows hw
  · intro P T j hp ht hP hT hs
    have lift_sub (S : Finset H) (U : Finset (G × ZMod 3)) (h : S ⊆ image e.symm U) :
        image e S ⊆ U := by
      calc
        _ ⊆ image e (image e.symm U) := Finset.map_subset_map.mpr h
        _ = _ := round_trip e U
    have hh := high_success_image e (image e.symm (fiber E)) P T
    rw [round_trip e] at hh
    rw [←hh] at hs
    simpa only [image,Finset.card_map] using local_endpoints hw (image e P) (image e T) j
      (lift_sub _ _ hp) (lift_sub _ _ ht) hP.map hT.map hs

private local instance nonzero_ambient {D : ℕ} (q : Fin D → ℕ) [∀ i, NeZero (q i)] :
    NeZero ((∏ i, q i)*3) :=
  ⟨mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (q i)) (by decide)⟩

theorem local_crt {D : ℕ} (q : Fin D → ℕ) (hq : Function.Injective q)
    (hp : ∀ i, Nat.Prime (q i)) (h3 : ∀ i, Nat.Coprime 3 (q i)) [∀ i, NeZero (q i)]
    {C : ℝ} {E : Finset (∀ i, ZMod (q i))} (hw : Witness C E) :
    LocalOn C E (CubicSiftCrtWitnessAudit.ambient_ring q hq hp h3).toAddEquiv :=
  local_on_equiv _ hw

end
end CubicSiftLocalWitnessAudit

#print axioms CubicSiftLocalWitnessAudit.high_fiber
#print axioms CubicSiftLocalWitnessAudit.local_witness
#print axioms CubicSiftLocalWitnessAudit.local_on_equiv
#print axioms CubicSiftLocalWitnessAudit.local_crt
