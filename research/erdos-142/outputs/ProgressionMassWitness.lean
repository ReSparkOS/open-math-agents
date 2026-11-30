import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! The endpoint branch counts of a one-dimensional circle pixel construction.
The continuum identification of the normalized finite sum with Haar progression
mass is given by the endpoint conditioning argument in the accompanying paper. -/
namespace ProgressionMassWitness

def middleCell (side i k : ℕ) (lift carry : Fin 2) : ℕ :=
  ((i+k+side*lift.val+carry.val)/2)%side

def marked (A : Finset ℕ) : Finset ℕ := A.image (fun a => 2*a)

def pixelCount (side : ℕ) (C : Finset ℕ) : ℕ :=
  ∑ i ∈ C, ∑ k ∈ C, ∑ e : Fin 2, ∑ d : Fin 2,
    if middleCell side i k e d ∈ C then 1 else 0

noncomputable def pixelDensity (side : ℕ) (C : Finset ℕ) : ℝ := C.card / (side : ℝ)

noncomputable def pixelMass (side : ℕ) (C : Finset ℕ) : ℝ :=
  (pixelCount side C : ℝ) / (4*(side:ℝ)^2)

theorem branch_iff {A : Finset ℕ} {N a c : ℕ} (sub : A ⊆ Finset.range N)
    (free : ThreeAPFree (A : Set ℕ)) (ha : a∈A) (hc : c∈A) (e d : Fin 2) :
    middleCell (4*N) (2*a) (2*c) e d ∈ marked A ↔ a=c ∧ e=0 := by
  have al := Finset.mem_range.mp (sub ha)
  have cl := Finset.mem_range.mp (sub hc)
  have dl := d.isLt
  fin_cases e
  · have cell : middleCell (4*N) (2*a) (2*c) 0 d = a+c := by
      unfold middleCell
      simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    change middleCell (4*N) (2*a) (2*c) 0 d ∈ marked A ↔ a=c ∧ (0:Fin 2)=0
    rw [cell]
    constructor
    · intro h
      obtain ⟨b,hb,eqn⟩ := Finset.mem_image.mp h
      change 2*b=a+c at eqn
      have mid : a+c=b+b := by omega
      have := free ha hb hc mid
      exact ⟨by omega,rfl⟩
    · rintro ⟨eqn,_⟩
      exact Finset.mem_image.mpr ⟨a,ha,show 2*a=a+c by omega⟩
  · have cell : middleCell (4*N) (2*a) (2*c) 1 d = a+c+2*N := by
      unfold middleCell
      simp only [Fin.val_one,Nat.mul_one]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    change middleCell (4*N) (2*a) (2*c) 1 d ∈ marked A ↔ a=c ∧ (1:Fin 2)=0
    rw [cell]
    constructor
    · intro h
      obtain ⟨b,hb,eqn⟩ := Finset.mem_image.mp h
      change 2*b=a+c+2*N at eqn
      have := Finset.mem_range.mp (sub hb)
      omega
    · intro h
      exact False.elim (by simpa using h.2)

private theorem double_inj : Function.Injective (fun a : ℕ => 2*a) := by
  intro a b eqn
  change 2*a=2*b at eqn
  omega

theorem exact_count {A : Finset ℕ} {N : ℕ} (sub : A ⊆ Finset.range N)
    (free : ThreeAPFree (A : Set ℕ)) : pixelCount (4*N) (marked A) = 2*A.card := by
  classical
  unfold pixelCount
  change ∑ i ∈ A.image _, ∑ k ∈ A.image _, _ = _
  simp_rw [Finset.sum_image (g:=fun a : ℕ => 2*a) double_inj.injOn]
  calc
    _ = ∑ a ∈ A, ∑ c ∈ A, (if a=c then 2 else 0) := by
      refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun c hc => ?_))
      simp_rw [branch_iff sub free ha hc]
      by_cases eqn : a=c <;> simp [eqn]
    _ = _ := by simp [Finset.sum_ite_eq,Nat.mul_comm]

theorem exact_statistics {A : Finset ℕ} {N : ℕ} (hN : 0<N)
    (sub : A ⊆ Finset.range N) (free : ThreeAPFree (A : Set ℕ)) :
    marked A ⊆ Finset.range (4*N) ∧
    pixelDensity (4*N) (marked A) = (A.card:ℝ)/(4*N) ∧
    pixelMass (4*N) (marked A) = (A.card:ℝ)/(32*(N:ℝ)^2) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    have := Finset.mem_range.mp (sub ha)
    exact Finset.mem_range.mpr (by omega)
  · simp [pixelDensity,marked,Finset.card_image_of_injective _ double_inj]
  · rw [pixelMass,exact_count sub free]
    push_cast
    field_simp
    ring

theorem scalar_bound {N : ℕ} (hN : 0<N) (k : ℕ) {P : ℝ} (budget : P≤(N:ℝ)^2/4) :
    (31/128:ℝ)*k ≤ (N:ℝ)*(k/(4*(N:ℝ))) - P*(k/(32*(N:ℝ)^2)) := by
  have pos : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have factor : 0 ≤ (k:ℝ)/(32*(N:ℝ)^2) := by positivity
  have upper := mul_le_mul_of_nonneg_right budget factor
  have first : (N:ℝ)*(k/(4*(N:ℝ))) = k/4 := by field_simp
  have second : (N:ℝ)^2/4*(k/(32*(N:ℝ)^2)) = k/128 := by field_simp; ring
  rw [first]
  rw [second] at upper
  linarith

/-- The same occupied cells witness the sharp count and the scalar lower estimate. -/
theorem roth_witness (N : ℕ) (hN : 0<N) :
    ∃ C : Finset ℕ, C ⊆ Finset.range (4*N) ∧
      pixelDensity (4*N) C = (rothNumberNat N:ℝ)/(4*N) ∧
      pixelMass (4*N) C = (rothNumberNat N:ℝ)/(32*(N:ℝ)^2) ∧
      ∀ P : ℝ, P≤(N:ℝ)^2/4 →
        (31/128:ℝ)*rothNumberNat N ≤ N*pixelDensity (4*N) C - P*pixelMass (4*N) C := by
  obtain ⟨A,sub,sz,free⟩ := rothNumberNat_spec N
  obtain ⟨range,dens,mass⟩ := exact_statistics hN sub free
  rw [sz] at dens mass
  refine ⟨marked A,range,dens,mass,?_⟩
  intro P budget
  rw [dens,mass]
  exact scalar_bound hN _ budget

#print axioms branch_iff
#print axioms exact_count
#print axioms roth_witness
end ProgressionMassWitness
