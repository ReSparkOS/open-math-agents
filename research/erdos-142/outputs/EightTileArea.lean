import SevenTileArea

/-! The eighth open triangle and the area of its union with the seven-polygon tile. -/
namespace EightTileArea

open Set MeasureTheory RefinedRowGeometry SevenRowGeometry
open private strip strip_area measurable_strip from SevenTileArea
noncomputable section

/-- The three strict half-plane conditions in physical coordinates. -/
def extra (p : Pt) : Prop :=
  -(31/50)*p.1+2189/3000 < p.2 ∧
  p.2 < -(18/25)*p.1+233/300 ∧ p.2 < -(1/5)*p.1+2257/4000

theorem extra_iff_parameters (p : Pt) :
    extra p ↔
      let a := 1-2*p.1
      let b := 1-2*p.2
      let n := 1/2-a-b
      509/1500-(19/50)*a < n ∧ n < 1/3-(7/25)*a ∧ 143/2000-a/5 < b := by
  dsimp [extra]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem measurable_extra : MeasurableSet {p : Pt | extra p} := by
  simp only [extra,Set.ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> fun_prop

theorem extra_disjoint : Disjoint {p : Pt | SevenTileHeight.tile p} {p | extra p} := by
  apply Set.disjoint_left.mpr
  intro p hp he
  rcases he with ⟨h₁,h₂,h₃⟩
  rcases hp with hp | ⟨w,i,j,hq,rfl⟩
  · rcases hp.2.2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;> linarith
  · obtain ⟨⟨_,_,_,_⟩,_,_,ht⟩ := hq
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,⟨_,_⟩ | ⟨_,_,_,_,_,_⟩⟩ <;>
      simp only [lift,n,a,b,Int.cast_zero,Int.cast_one] at * <;> linarith

private def leftStrip := strip (397/1008) (2549/6240) (-31/50) (2189/3000) (-1/5) (2257/4000)
private def rightStrip := strip (2549/6240) (47/100) (-31/50) (2189/3000) (-18/25) (233/300)

private theorem extra_strips : {p : Pt | extra p} = leftStrip ∪ rightStrip := by
  ext p
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    by_cases h : p.1 ≤ 2549/6240
    · left; change (_ < _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _
      repeat' first | apply And.intro | linarith
    · right; change (_ < _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _
      repeat' first | apply And.intro | linarith
  · rintro (⟨⟨h₁,h₂⟩,h₃,h₄⟩ | ⟨⟨h₁,h₂⟩,h₃,h₄⟩)
    all_goals dsimp [leftStrip,rightStrip] at *
              repeat' first | apply And.intro | linarith

theorem volume_extra : volume {p : Pt | extra p} = ENNReal.ofReal (3682561/15724800000) := by
  have hd : Disjoint leftStrip rightStrip := by
    apply Set.disjoint_left.mpr
    intro p hl hr
    linarith [hl.1.2,hr.1.1]
  rw [extra_strips,measure_union hd (measurable_strip ..)]
  unfold leftStrip rightStrip
  rw [strip_area _ _ _ _ _ _ (by norm_num) (by rintro x ⟨h,g⟩; linarith),
      strip_area _ _ _ _ _ _ (by norm_num) (by rintro x ⟨h,g⟩; linarith)]
  norm_num [← ENNReal.ofReal_add]

theorem volume_tile :
    volume {p : Pt | SevenTileHeight.tile p ∨ extra p} =
      ENNReal.ofReal (6937277575883/23625000000000) := by
  change volume ({p : Pt | SevenTileHeight.tile p} ∪ {p | extra p}) = _
  rw [measure_union extra_disjoint measurable_extra,SevenTileArea.volume_tile,volume_extra]
  norm_num [← ENNReal.ofReal_add]

#print axioms volume_tile
#print axioms measurable_extra
end
end EightTileArea
