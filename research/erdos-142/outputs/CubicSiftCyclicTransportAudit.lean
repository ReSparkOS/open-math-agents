import CubicSiftEndpointCostAudit
import CubicSiftLocalAudit

/-! The finite endpoint statement is invariant under additive isomorphisms.
Counts include the trivial progression and the zero difference. -/

namespace CubicSiftCyclicTransportAudit
open scoped BigOperators Classical
open CubicSiftLocalAudit CubicSiftEndpointCostAudit
noncomputable section

variable {G H : Type*} [Fintype G] [Fintype H] [AddCommGroup G] [AddCommGroup H]

def density (E : Finset G) : ℝ := (E.card : ℝ) / Fintype.card G
def level : ℝ := (1-1/(2:ℝ)^10)*(1+1/(2:ℝ)^7)
def shifts (E : Finset G) : Finset G := Finset.univ.filter (fun t => level ≤ R E t)

/-- Low normalized AP count and failure of the cubic endpoint-cost budget,
with all endpoint sets and all successful differences tested. -/
def Witness (C : ℝ) (E : Finset G) : Prop :=
  E.Nonempty ∧
  (rows E : ℝ) / (Fintype.card G : ℝ)^2 < (density E)^3 / 4 ∧
  ∀ A B : Finset G, A.Nonempty → B.Nonempty → 1-1/(2:ℝ)^12 ≤ success A B (shifts E) →
    C * (1+Real.log (1/density E))^3 < endpointCost A * endpointCost B

abbrev image (e : G ≃+ H) (E : Finset G) : Finset H := E.map e.toEquiv.toEmbedding

omit [Fintype G] [Fintype H] in
theorem image_mem (e : G ≃+ H) (E : Finset G) (x : G) :
    e x ∈ image e E ↔ x ∈ E := by simp [image]

theorem sum_image {V : Type*} [AddCommMonoid V] (e : G ≃+ H) (f : H → V) :
    ∑ x, f (e x) = ∑ y, f y := Equiv.sum_comp e.toEquiv f

theorem density_image (e : G ≃+ H) (E : Finset G) :
    density (image e E) = density E := by
  simp only [density,image,Finset.card_map,Fintype.card_congr e.toEquiv]

theorem rows_image (e : G ≃+ H) (E : Finset G) :
    rows (image e E) = rows E := by
  unfold rows
  rw [← sum_image e (fun x => ∑ d, row (image e E) x d)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← sum_image e (fun d => row (image e E) (e x) d)]
  simp only [row,← map_add,image_mem]

theorem correlation_image (e : G ≃+ H) (E : Finset G) (t : G) :
    R (image e E) (e t) = R E t := by
  have h : overlap (image e E) (e t) = overlap E t := by
    unfold overlap
    rw [← sum_image e (fun x => pair (image e E) x (e t))]
    simp only [pair,← map_add,image_mem]
  simp only [R,h,image,Finset.card_map,Fintype.card_congr e.toEquiv]

theorem weight_image (e : G ≃+ H) (A : Finset G) (x : G) :
    weight (image e A) (e x) = weight A x := by
  simp only [weight,CubicSiftProductMomentAudit.density,CubicSiftMomentAudit.mass,
    image_mem,Finset.card_map,Fintype.card_congr e.toEquiv]

private theorem cost_image (e : G ≃+ H) (A : Finset G) :
    endpointCost (image e A) = endpointCost A := by
  simp only [endpointCost,CubicSiftProductMomentAudit.cost,Finset.card_map,Fintype.card_congr e.toEquiv]

private theorem success_image (e : G ≃+ H) (E A B : Finset G) :
    success (image e A) (image e B) (shifts (image e E)) = success A B (shifts E) := by
  unfold success
  simp only [Fintype.sum_prod_type]
  rw [← sum_image e]
  apply Finset.sum_congr rfl
  intro x _
  rw [← sum_image e]
  simp only [shifts,Finset.mem_filter,Finset.mem_univ,true_and,
    ← map_sub,correlation_image,weight_image]

omit [Fintype G] [Fintype H] in
lemma round_trip (e : G ≃+ H) (A : Finset H) : image e (image e.symm A) = A := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [image_mem,← e.symm_apply_apply y]
  simp [image]

theorem transport (e : G ≃+ H) {C : ℝ} {E : Finset G} (hw : Witness C E) :
    Witness C (image e E) := by
  obtain ⟨hne,hrow,hw⟩ := hw
  refine ⟨hne.map, ?_, ?_⟩
  · simpa only [rows_image,density_image,Fintype.card_congr e.toEquiv] using hrow
  · intro A B ha hb hs
    let A' := image e.symm A
    let B' := image e.symm B
    have a : image e A' = A := round_trip e A
    have b : image e B' = B := round_trip e B
    have hh := hw A' B' ha.map hb.map (by rwa [← success_image e, a, b])
    have ca := (congrArg endpointCost a).symm.trans (cost_image e A')
    have cb := (congrArg endpointCost b).symm.trans (cost_image e B')
    rwa [density_image,ca,cb]

#print axioms transport
end
end CubicSiftCyclicTransportAudit
