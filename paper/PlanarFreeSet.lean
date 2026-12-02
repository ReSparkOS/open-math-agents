import SeamPoleHeadline

open MeasureTheory RefinedRowGeometry RefinedTileHeight

namespace PlanarFreeSet

theorem witness_unit {p : Pt} (hp : p ∈ SeamPoleMass.witness) : unitOpen p :=
  hp.elim (SeamPoleHeadline.geometry.old_unit p) (SeamPoleHeadline.geometry.patch_unit p)

theorem potential : ∃ (h : Pt → ℝ) (B : ℝ), MeasurableSet SeamPoleMass.witness ∧
    Measurable h ∧ (∀ p ∈ SeamPoleMass.witness, 0 ≤ h p ∧ h p ≤ B) ∧
    ∀ x ∈ SeamPoleMass.witness, ∀ y ∈ SeamPoleMass.witness, ∀ z ∈ SeamPoleMass.witness,
      ModRow x y z → chord x z ≤ h x + h z - 2*h y := by
  obtain ⟨_,h,B,mh,bh,gh⟩ := HorizonCornerBase.params.admissible_scorePatch
  obtain ⟨_,mh₂,bh₂,gh₂⟩ := TopPatchTransfer.admissible HorizonCornerHeadline.geometry mh
    (fun p hp => bh p (HorizonCornerMass.old_mem hp).1)
    (fun x y z hx hy hz => gh x y z (HorizonCornerMass.old_mem hx).1
      (HorizonCornerMass.old_mem hy).1 (HorizonCornerMass.old_mem hz).1)
  obtain ⟨ms,mf,bf,gf⟩ := ConvexPatchTransfer.admissible SeamPoleHeadline.geometry mh₂
    (fun p hp => bh₂ p (HorizonSeamMass.old_mem hp).1)
    (fun x y z hx hy hz => gh₂ x y z (HorizonSeamMass.old_mem hx).1
      (HorizonSeamMass.old_mem hy).1 (HorizonSeamMass.old_mem hz).1)
  exact ⟨_,_,ms,mf,bf,fun x hx y hy z hz => gf x y z hx hy hz⟩

theorem reducible (s : Finset Pt) (ne : s.Nonempty) (sub : ↑s ⊆ SeamPoleMass.witness) :
    ∃ y ∈ s, ∀ x ∈ s, ∀ z ∈ s, ModRow x y z → x = z := by
  obtain ⟨h,_,_,_,_,gain⟩ := potential
  obtain ⟨y,hy,maximum⟩ := Finset.exists_max_image s h ne
  refine ⟨y,hy,?_⟩
  intro x hx z hz row
  have g := gain x (sub hx) y (sub hy) z (sub hz) row
  have a := maximum x hx
  have b := maximum z hz
  unfold chord at g
  apply Prod.ext <;> nlinarith [sq_nonneg (x.1-z.1), sq_nonneg (x.2-z.2)]

#print axioms witness_unit
#print axioms potential
#print axioms reducible
end PlanarFreeSet
