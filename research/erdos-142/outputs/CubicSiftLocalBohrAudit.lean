import CubicSiftLocalAudit
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Literal rank-one Bohr sets, radii, regularity and the early convolution
increment in the order-three localization of the sifting counterexample. -/

open scoped BigOperators ComplexConjugate Classical
open Finset CubicSiftLocalAudit

namespace CubicSiftLocalBohrAudit

variable {K V : Type*}

/-- Raghavan's Definition A.1, using the complex chord distance. -/
noncomputable def bohr [Fintype K] [AddCommGroup K] (Λ : Finset (AddChar K ℂ)) (ρ : ℝ) : Finset K :=
  univ.filter fun x => ∀ γ ∈ Λ, ‖1-γ x‖ ≤ ρ

/-- Definition A.2 with the unrounded real cardinalities and rank |Λ|. -/
def RegularAt [Fintype K] [AddCommGroup K] (Λ : Finset (AddChar K ℂ)) (ρ : ℝ) : Prop :=
  ∀ κ : ℝ, |κ| ≤ 1/(100*(Λ.card:ℝ)) →
    (1-100*(Λ.card:ℝ)*|κ|)*((bohr Λ ρ).card:ℝ) ≤ ((bohr Λ ((1+κ)*ρ)).card:ℝ) ∧
    ((bohr Λ ((1+κ)*ρ)).card:ℝ) ≤ (1+100*(Λ.card:ℝ)*|κ|)*((bohr Λ ρ).card:ℝ)

variable (V) [AddCommGroup V]

/-- The two frequencies are the standard character and its inverse, pulled back
from the final factor. The boolean controls the sign. -/
noncomputable def character (inverse : Bool) : AddChar (V × ZMod 3) ℂ :=
  let χ : AddChar (V × ZMod 3) ℂ := ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.snd V (ZMod 3))
  if inverse then -χ else χ

private lemma third_neg (j : ZMod 3) : j+j = -j := by revert j; decide

private lemma chord_lower (j : ZMod 3) (hj : j ≠ 0) :
    (3/2:ℝ) ≤ ‖1-ZMod.stdAddChar j‖ := by
  let ζ : ℂ := ZMod.stdAddChar j
  have not_one : ζ ≠ 1 := by
    intro h; apply hj; apply ZMod.injective_stdAddChar; simpa [ζ] using h
  have cube : ζ*ζ*ζ=1 := by
    dsimp [ζ]; rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,third_neg,neg_add_cancel,
      AddChar.map_zero_eq_one]
  have cyc : ζ*ζ+ζ+1=0 := by
    have : (ζ-1)*(ζ*ζ+ζ+1)=0 := by linear_combination cube
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr not_one)
  have square : ζ*ζ=conj ζ := by
    dsimp [ζ]; rw [← AddChar.map_add_eq_mul,third_neg,← AddChar.inv_apply_eq_conj,AddChar.map_neg_eq_inv]
  rw [square] at cyc
  have hr := congrArg Complex.re cyc
  simp only [Complex.add_re,Complex.conj_re,Complex.one_re,Complex.zero_re] at hr
  calc
    (3/2:ℝ) = (1-ζ).re := by simp only [Complex.sub_re,Complex.one_re]; linarith
    _ ≤ _ := Complex.re_le_norm _

theorem character_double (x : V × ZMod 3) : character V true (x+x) = character V false x := by
  change ZMod.stdAddChar (-(x.2+x.2)) = ZMod.stdAddChar x.2
  rw [third_neg, neg_neg]

theorem character_inverse (x : V × ZMod 3) : character V true x = (character V false x)⁻¹ :=
  AddChar.map_neg_eq_inv ZMod.stdAddChar x.2

variable [Fintype V]

theorem bohr_fiber (inv : Bool) {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    bohr {character V inv} ρ = fiber (univ : Finset V) := by
  ext ⟨x,j⟩
  simp only [bohr,mem_filter,mem_univ,true_and,mem_singleton,forall_eq,
    mem_fiber]
  by_cases hj : j=0
  · subst j; cases inv <;> simp [character,lo]
  · have nh : ¬ ‖1 - character V inv (x,j)‖ ≤ ρ := by
      cases inv with
      | false => exact not_le.mpr (hi.trans_lt ((by norm_num : (1:ℝ) < 3/2).trans_le (chord_lower j hj)))
      | true => exact not_le.mpr (hi.trans_lt ((by norm_num : (1:ℝ) < 3/2).trans_le (chord_lower (-j) (neg_ne_zero.mpr hj))))
    simp [nh,hj]

theorem quarter_fiber (inv : Bool) : bohr {character V inv} (1/4) = fiber (univ : Finset V) :=
  bohr_fiber V inv (by norm_num) (by norm_num)

theorem regular_dilates (inv : Bool) {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1/4) :
    RegularAt {character V inv} ρ := by
  intro κ hk
  simp only [card_singleton,Nat.cast_one,mul_one] at hk ⊢
  obtain ⟨klo,khi⟩ := abs_le.mp hk
  have lo' : 0 ≤ (1+κ)*ρ := mul_nonneg (by linarith) lo
  have hi' : (1+κ)*ρ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right khi lo]
  rw [bohr_fiber V inv lo (by linarith),bohr_fiber V inv lo' hi']
  constructor <;> nlinarith [mul_nonneg (abs_nonneg κ) (show 0 ≤ ((fiber (univ : Finset V)).card:ℝ) by positivity)]

/-- Doubling takes the original Bohr set onto the inverse-character Bohr set
when doubling is onto on the old group. -/
theorem doubled_bohr (onto : Function.Surjective (fun x : V => x+x)) {ρ : ℝ}
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    (bohr {character V false} ρ).image (fun x => x+x) = bohr {character V true} ρ := by
  rw [bohr_fiber V false lo hi,bohr_fiber V true lo hi]
  ext ⟨y,j⟩
  simp only [mem_image,mem_fiber,mem_univ,true_and]
  constructor
  · rintro ⟨⟨x,i⟩,hi,hxy⟩
    have : i=0 := (mem_fiber _ _ _).mp hi |>.2
    have := congrArg Prod.snd hxy; simpa [‹i=0›] using this.symm
  · rintro rfl; obtain ⟨x,hx⟩ := onto y
    exact ⟨(x,0),by simp,by simp [Prod.mk_add_mk,hx]⟩

/-- Uniform convolution of the mean-one indicators of the embedded set and its
ambient subgroup. This is Raghavan's μ_A * μ_B evaluated at each point. -/
theorem indicator_convolution (E : Finset V) (hne : E.Nonempty) (x : V) (j : ZMod 3) :
    (∑ y : V × ZMod 3, normalizedIndicator (fiber E) y *
      normalizedIndicator (fiber (univ : Finset V)) ((x,j)-y)) /
        (Fintype.card (V × ZMod 3) : ℝ) = if j=0 then 3 else 0 := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hE : (E.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [Fintype.sum_prod_type]
  simp only [Prod.mk_sub_mk,normalizedIndicator,mem_fiber,mem_univ,true_and,
    card_fiber,Finset.card_univ,index_three,Nat.cast_mul,Nat.cast_ofNat]
  by_cases hj : j=0
  · subst j
    simp [ite_mul,mul_ite,Finset.sum_ite_mem,hV]; field_simp
  · have vanish (a : V) (i : ZMod 3) :
        (if a∈E ∧ i=0 then 3*(Fintype.card V:ℝ)/E.card else 0) *
        (if j-i=0 then 3*(Fintype.card V:ℝ)/Fintype.card V else 0) = 0 := by
      by_cases hi : i=0 <;> simp [hi,hj]
    simp only [vanish,Finset.sum_const_zero,zero_div,if_neg hj]

omit [AddCommGroup V] in
theorem coset_density (E : Finset V) (j : ZMod 3) :
    (((fiber E) ∩ ((univ : Finset V) ×ˢ {j})).card : ℝ) /
        ((univ : Finset V) ×ˢ {j}).card =
      if j=0 then (E.card:ℝ)/Fintype.card V else 0 := by
  rw [card_in_tag_coset]; by_cases h : j=0 <;> simp [h]

theorem convolution_max (E : Finset V) (hne : E.Nonempty) :
    IsGreatest (Set.range (fun z : V × ZMod 3 =>
      (∑ y : V × ZMod 3, normalizedIndicator (fiber E) y *
        normalizedIndicator (fiber (univ : Finset V)) (z-y)) /
          (Fintype.card (V × ZMod 3) : ℝ))) (3 : ℝ) := by
  constructor
  · exact ⟨(0,0),by simpa using indicator_convolution V E hne 0 0⟩
  · rintro a ⟨⟨x,j⟩,rfl⟩
    exact (indicator_convolution V E hne x j).le.trans (by split_ifs <;> norm_num)

end CubicSiftLocalBohrAudit

#print axioms CubicSiftLocalBohrAudit.character_double
#print axioms CubicSiftLocalBohrAudit.character_inverse
#print axioms CubicSiftLocalBohrAudit.bohr_fiber
#print axioms CubicSiftLocalBohrAudit.quarter_fiber
#print axioms CubicSiftLocalBohrAudit.regular_dilates
#print axioms CubicSiftLocalBohrAudit.doubled_bohr
#print axioms CubicSiftLocalBohrAudit.indicator_convolution
#print axioms CubicSiftLocalBohrAudit.coset_density
#print axioms CubicSiftLocalBohrAudit.convolution_max
