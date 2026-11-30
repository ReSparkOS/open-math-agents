import DyadicHeightBarrier
import RefinedTileHeight

/-! Consequences of the physical chord inequality alone, including half-period
ties, strict descent on mixed rows, and a bound on every dyadic segment. -/
namespace OrderedHeightRows
open RefinedRowGeometry (Pt lift ModRow)
open RefinedTileHeight (chord)
open DyadicHeightBarrier (blend)
noncomputable section

def pays (S : Set Pt) (H : Pt → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ModRow x y z → chord x z ≤ H x + H z - 2*H y

private theorem repeated (w : Pt) (a b i j : ℤ) :
    ModRow (lift w a b) (lift w i j) (lift w a b) := by
  refine ⟨a-i,b-j,?_,?_⟩ <;> simp [lift] <;> ring

theorem tag_tie {S : Set Pt} {H : Pt → ℝ} (rows : pays S H) {w : Pt} {a b i j : ℤ}
    (h₁ : lift w a b ∈ S) (h₂ : lift w i j ∈ S) : H (lift w a b)=H (lift w i j) := by
  have l := rows _ h₁ _ h₂ _ h₁ (repeated w a b i j)
  have r := rows _ h₂ _ h₁ _ h₂ (repeated w i j a b)
  simp only [chord,sub_self,zero_pow (by decide : 2≠0),add_zero] at l r
  linarith

theorem return_drop {S : Set Pt} {H : Pt → ℝ} (rows : pays S H) {p m e : Pt}
    (hp : p∈S) (hm : m∈S) (he : e∈S) (row : ModRow p m e)
    (adv : H p < H m + chord p e) : H m < H e := by
  linarith only [rows _ hp _ hm _ he row,adv]

theorem ordered_drop {S : Set Pt} {H : Pt → ℝ} (rows : pays S H) {p m e : Pt}
    (hp : p∈S) (hm : m∈S) (he : e∈S) (row : ModRow p m e)
    (order : H p ≤ H m) (different : p≠e) : H m < H e := by
  apply return_drop rows hp hm he row
  have pos : 0<chord p e := by
    by_contra! non
    unfold chord at non
    apply different
    ext <;> nlinarith only [non,sq_nonneg (p.1-e.1),sq_nonneg (p.2-e.2)]
  linarith

theorem segment_bound {S T : Set Pt} {H : Pt → ℝ} (rows : pays S H) (inside : T⊆S)
    (closed : ∀ x ∈ T, ∀ y ∈ T, blend x y (1/2)∈T)
    {p q : Pt} (hp : p∈T) (hq : q∈T) {b : ℝ} (lp : H p < b) (lq : H q < b)
    (n k : ℕ) (hk : k≤2^n) : H (blend p q ((k:ℝ)/2^n))<b := by
  apply DyadicHeightBarrier.strict_barrier H closed _ hp hq lp lq n k hk
  intro x hx y hy
  have row : ModRow x (blend x y (1/2)) y := by
    refine ⟨0,0,?_,?_⟩ <;> simp [blend] <;> ring
  have pay := rows _ (inside hx) _ (inside (closed x hx y hy)) _ (inside hy) row
  have nn : 0≤chord x y := by unfold chord; positivity
  linarith only [pay,nn]

#print axioms tag_tie
#print axioms ordered_drop
#print axioms segment_bound
end
end OrderedHeightRows

