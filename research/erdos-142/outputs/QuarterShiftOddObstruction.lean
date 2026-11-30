import VariableCutGeometry
import RefinedTileHeight

/-! Any two odd lifts at each of these reciprocal bases form a strict
four-row contradiction. All newly proposed bases with a>1/2 have their
reciprocal bases in the unchanged guarded strip of message 0168. -/
namespace QuarterShiftOddObstruction
open VariableCutGeometry (Pt ModRow unitOpen lift a n lowGuard strip Q)
open RefinedTileHeight (chord)

noncomputable section

def partner (w : Pt) : Pt := (w.1+1/2,w.2-1/2)

/-- Added part of the one-bit base in board 0168, retaining the guard and roof. -/
def extension (η : ℝ) (w : Pt) : Prop :=
  unitOpen w ∧ η<n w ∧ n w<453/1120 ∧ 1/2<a w ∧
    (n w<173/560 ∨ n w<173/560+a w-11/112) ∧ lowGuard w

theorem partner_a (w : Pt) : a (partner w)=a w-1/2 := by
  unfold a RefinedRowGeometry.a partner
  dsimp; ring

theorem partner_n (w : Pt) : n (partner w)=n w := by
  unfold n partner
  dsimp; ring

/-- This applies pointwise to every extension point, not solely the witness. -/
theorem partner_in_strip {η : ℝ} {w : Pt} (hη : 0≤η) (he : extension η w) :
    strip η (partner w) := by
  obtain ⟨⟨x,X,y,Y⟩,en,eN,ext,_,guard⟩ := he
  have ext' : w.1<1/2 := by unfold a RefinedRowGeometry.a at ext; linarith
  have positive : 0<n w := hη.trans_lt en
  have eq : n w = w.1+w.2-111/80 := rfl
  have low : n w<173/560 := by linarith only [eq,ext',Y]
  have hu : unitOpen (partner w) := by
    unfold unitOpen RefinedRowGeometry.unitOpen partner
    exact ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩
  have ac : a w<1 := by unfold a RefinedRowGeometry.a; linarith
  have increase : (49/80-a w)*(107/560+2*n w) ≤
      (49/80-(a w-1/2))*(107/560+2*n w) := by nlinarith only [positive]
  refine ⟨hu,by rwa [partner_n],by rwa [partner_n],by rw [partner_a]; linarith only [ac],
    Or.inl (by rwa [partner_n]),?_⟩
  unfold lowGuard at guard ⊢
  rw [partner_n,partner_a]
  rcases guard with h | h | ⟨h₁,h₂⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.trans_le increase))
  · exact Or.inr (Or.inr ⟨h₁,h₂.trans_le increase⟩)

/-- The tag pairs can use any desired zero-tag patch; they are always present. -/
theorem partner_tags {η : ℝ} {w : Pt} (hη : 0≤η) (he : extension η w) (patch : Pt→Prop) :
    Q η patch (partner w) 1 0 ∧ Q η patch (partner w) 0 1 :=
  ⟨⟨partner_in_strip hη he,Or.inl ⟨rfl,rfl⟩⟩,
    ⟨partner_in_strip hη he,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩

theorem odd_chord (w : Pt) : chord (lift w 1 0) (lift w 0 1)=1/2 := by
  simp only [chord,lift,RefinedRowGeometry.lift,Int.cast_zero,Int.cast_one]
  ring

theorem four_rows (w : Pt) :
    ModRow (lift w 1 0) (lift (partner w) 1 0) (lift w 0 1) ∧
    ModRow (lift w 1 0) (lift (partner w) 0 1) (lift w 0 1) ∧
    ModRow (lift (partner w) 1 0) (lift w 1 0) (lift (partner w) 0 1) ∧
    ModRow (lift (partner w) 1 0) (lift w 0 1) (lift (partner w) 0 1) := by
  refine ⟨⟨-1,1,?_,?_⟩,⟨0,0,?_,?_⟩,⟨0,0,?_,?_⟩,⟨1,-1,?_,?_⟩⟩ <;>
    simp only [lift,RefinedRowGeometry.lift,partner,Int.cast_one,Int.cast_zero,Int.cast_neg] <;> ring

/-- No real height (bounded or not) pays all four ordinary squared chords. -/
theorem four_lifts_impossible (w : Pt) (S : Pt→Prop) (height : Pt→ℝ)
    (gain : ∀ x y z, S x → S y → S z → ModRow x y z →
      chord x z ≤ height x+height z-2*height y)
    (x₁ : S (lift w 1 0)) (x₂ : S (lift w 0 1))
    (z₁ : S (lift (partner w) 1 0)) (z₂ : S (lift (partner w) 0 1)) : False := by
  obtain ⟨r₁,r₂,r₃,r₄⟩ := four_rows w
  have h₁ := gain _ _ _ x₁ z₁ x₂ r₁
  have h₂ := gain _ _ _ x₁ z₂ x₂ r₂
  have h₃ := gain _ _ _ z₁ x₁ z₂ r₃
  have h₄ := gain _ _ _ z₁ x₂ z₂ r₄
  rw [odd_chord] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

/-- The proposed extension cannot add both odd sheets at even a single base
if the old two odd sheets remain occupied above its partner. -/
theorem no_double_extension {η : ℝ} (hη : 0≤η) (S : Pt→Prop) (height : Pt→ℝ)
    (gain : ∀ x y z, S x → S y → S z → ModRow x y z →
      chord x z ≤ height x+height z-2*height y)
    (original : ∀ q, strip η q → S (lift q 1 0) ∧ S (lift q 0 1))
    {w : Pt} (he : extension η w) : ¬(S (lift w 1 0) ∧ S (lift w 0 1)) := by
  rintro ⟨first,second⟩
  obtain ⟨other₁,other₂⟩ := original _ (partner_in_strip hη he)
  exact four_lifts_impossible w S height gain first second other₁ other₂

/-- a=53/100, b=29/400 and n=1/100, at Claude's exact trim 10^-7. -/
theorem rational_witness : extension (1/10000000) ((47/100,371/400) : Pt) := by
  norm_num [extension,unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,
    n,lowGuard]

#print axioms four_lifts_impossible
#print axioms partner_in_strip
#print axioms no_double_extension
#print axioms rational_witness
end
end QuarterShiftOddObstruction
