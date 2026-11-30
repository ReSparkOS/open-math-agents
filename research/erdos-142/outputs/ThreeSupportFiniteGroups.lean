import ThreeSupportInner
import PlanarFiniteAlphabet
import FiniteHeightRounding
import FiniteHeightConcentration

/-! Finite-dimensional product bounds for every odd modulus from the certified
three-support witness. Group dimension is 2k in k coordinate pairs. -/
namespace ThreeSupportFiniteGroups
open MeasureTheory Set ThreeSupportWindow ThreeSupportInner ThreeSupportTile
noncomputable section

def letters (m : ℕ) := ⌈(m:ℝ)^2*area⌉₊

theorem alphabet (m : ℕ) [NeZero m] :
    ∃ D : Finset (ZMod m × ZMod m), letters m ≤ D.card ∧
      ∃ h : ZMod m × ZMod m → ℝ,
      ∀ x∈D, ∀ y∈D, ∀ z∈D, x+z=y+y → x≠z → 2*h y < h x+h z := by
  obtain ⟨_,H,_,_,_,gain⟩ := admissible_scorePatch (ε:=trim) (η:=trim) (u:=trim) (t:=trim)
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
  have ap : 0<area := by norm_num [area]
  have mp : 0<m := NeZero.pos m
  have positive : 0<(m:ℝ)^2*area := by positivity
  refine PlanarFiniteAlphabet.alphabet_of_tile (T := fun p => p ∈ witness) m (letters m)
    (Nat.ceil_pos.mpr positive) measurable_witness ?_ ?_ H ?_
  · intro p hp
    have u := tile_unit p (witness_subset hp)
    exact ⟨⟨u.1.le,u.2.1⟩,⟨u.2.2.1.le,u.2.2.2⟩⟩
  · change (⌈(m:ℝ)^2*area⌉₊:ℝ)-1 < (m:ℝ)^2*volume.real witness
    rw [measureReal_def,volume_witness,ENNReal.toReal_ofReal ap.le]
    linarith only [Nat.ceil_lt_add_one positive.le]
  · intro x y z hx hy hz
    exact gain x y z (witness_subset hx) (witness_subset hy) (witness_subset hz)

theorem double_injective (m : ℕ) (odd : Odd m) :
    Function.Injective (fun x : ZMod m × ZMod m => x+x) := by
  obtain ⟨q,hq⟩ := odd
  have hm : m=2*q+1 := by omega
  have hzero := ZMod.natCast_self m
  have cast : 2*(q:ZMod m)+1=0 := by
    calc 2*(q:ZMod m)+1 = ((2*q+1:ℕ):ZMod m) := by push_cast; rfl
         _ = 0 := by rw [←hm]; exact hzero
  have scalar (a b : ZMod m) (ab : a+a=b+b) : a=b := by
    calc a = a*(2*(q:ZMod m)+1)-(q:ZMod m)*(a+a) := by ring
         _ = b*(2*(q:ZMod m)+1)-(q:ZMod m)*(b+b) := by rw [cast,ab]; simp
         _ = b := by ring
  intro x y e
  exact Prod.ext (scalar x.1 y.1 (congrArg Prod.fst e)) (scalar x.2 y.2 (congrArg Prod.snd e))

theorem product_lower_bound (m k : ℕ) [NeZero m] (odd : Odd m) :
    ∃ S : Finset (Fin k → ZMod m × ZMod m), ThreeAPFree (S : Set (Fin k → ZMod m × ZMod m)) ∧
      (letters m)^k ≤ (k*2^(letters m)+1)*S.card := by
  obtain ⟨D,card,h,gain⟩ := alphabet m
  obtain ⟨E,esub,ecard⟩ := Finset.exists_subset_card_eq card
  obtain ⟨S,free,size⟩ := FiniteHeightRounding.product_of_real_height (D:=E) (h:=h)
    (double_injective m odd) (fun x hx y hy z hz => gain x (esub hx) y (esub hy) z (esub hz)) k
  rw [ecard] at size
  exact ⟨S,free,size⟩

theorem concentrated_product (m k r : ℕ) [NeZero m] (odd : Odd m) (rp : 0<r)
    (radius : k≤r^2) :
    ∃ S : Finset (Fin k → ZMod m × ZMod m), ThreeAPFree (S : Set (Fin k → ZMod m × ZMod m)) ∧
      3*(letters m)^k ≤ 4*(2*(2^(letters m)*r)+1)*S.card := by
  obtain ⟨D,card,h,gain⟩ := alphabet m
  obtain ⟨E,esub,ecard⟩ := Finset.exists_subset_card_eq card
  let w := FiniteHeightRounding.weight E h
  have cap (x : ZMod m × ZMod m) (_hx : x∈E) : w x≤2^E.card :=
    FiniteHeightRounding.weight_bounded E h x
  have g : ∀ x∈E, ∀ y∈E, ∀ z∈E, x+z=y+y → x≠z → 2*w y<w x+w z := by
    intro x hx y hy z hz row ne
    exact FiniteHeightRounding.strict_gain
      (fun x hx y hy z hz => gain x (esub hx) y (esub hy) z (esub hz)) hx hy hz row ne
  obtain ⟨s,free,size⟩ := FiniteHeightConcentration.exists_cap E w (2^E.card)
    cap (double_injective m odd) g k r rp radius
  refine ⟨_,free,?_⟩
  simpa only [ecard] using size

#print axioms alphabet
#print axioms double_injective
#print axioms product_lower_bound
#print axioms concentrated_product
end
end ThreeSupportFiniteGroups

