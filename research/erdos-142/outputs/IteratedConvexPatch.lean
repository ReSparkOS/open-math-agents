import ConvexPatchTransfer

/-! Transfer across a second top patch after an arbitrary restriction of the
previous witness. The score on the first patch becomes part of the old score. -/
namespace IteratedConvexPatch
open RefinedRowGeometry (Pt ModRow)
open RefinedTileHeight (chord)
open Filter
noncomputable section

theorem transfer {K₀ P₀ K P : Pt → Prop} {η₀ η B : ℝ} {old : Pt → ℝ}
    (first : TopPatchTransfer.Geometry K₀ P₀ η₀)
    (second : ConvexPatchTransfer.Geometry K P η)
    (kept : ∀ p, K p → K₀ p ∨ P₀ p)
    (mh : Measurable old)
    (bh : ∀ p, K₀ p → 0 ≤ old p ∧ old p ≤ B)
    (gh : ∀ x y z, K₀ x → K₀ y → K₀ z → ModRow x y z →
      chord x z ≤ old x + old z - 2*old y)
    {θ : ℝ} (θp : 0<θ) (θl : θ<1)
    (mass : θ ≤ MeasureTheory.volume.real {p | K p ∨ P p}) (err : ℝ) (he : 0<err) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient θ+err)*
      Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N:ℝ) := by
  obtain ⟨_,mh₂,bh₂,gh₂⟩ := TopPatchTransfer.admissible first mh bh gh
  exact ConvexPatchTransfer.transfer second mh₂
    (fun p h => bh₂ p (kept p h))
    (fun x y z hx hy hz => gh₂ x y z (kept x hx) (kept y hy) (kept z hz))
    θp θl mass err he

#print axioms transfer
end
end IteratedConvexPatch

