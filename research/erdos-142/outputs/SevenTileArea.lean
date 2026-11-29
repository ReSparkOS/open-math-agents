import RefinedTileArea
import SevenTileHeight

/-! The area and squared-distance height of the same seven-polygon physical set. -/
namespace SevenTileArea

open Set MeasureTheory RefinedRowGeometry SevenRowGeometry
noncomputable section

/-- The four physical facets of the additional zero-tag polygon. -/
private def extra (p : Pt) : Prop :=
  p.2 < 1/2 ∧ p.2 < 233/300-(18/25)*p.1 ∧
    2257/4000-p.1/5 < p.2 ∧ 1279/2000-(2/5)*p.1 < p.2

private theorem patch_physical (w : Pt) : patch w ↔ extra (lift w 0 0) := by
  simp only [patch,a,b,extra,lift,Int.cast_zero,add_zero]
  constructor
  · rintro ⟨_,_,_,_,_,_⟩
    repeat' first | apply And.intro | linarith
  · rintro ⟨_,_,_,_⟩
    repeat' first | apply And.intro | linarith

private theorem patch_in_strip {w : Pt} (hp : patch w) :
    unitOpen w ∧ 1/60000 < n w ∧ n w < 1/3 := by
  rcases hp with ⟨h1,h2,h3,h4,h5,h6⟩
  simp only [unitOpen,n,a,b] at *
  repeat' first | apply And.intro | linarith

private theorem seven_set :
    {p : Pt | SevenTileHeight.tile p} =
      {p : Pt | RefinedTileHeight.tile p} ∪ {p : Pt | extra p} := by
  ext p
  change (P p ∨ _) ↔ (P p ∨ _) ∨ extra p
  constructor
  · rintro (hp | ⟨w,i,j,hq,rfl⟩)
    · exact Or.inl (Or.inl hp)
    · obtain ⟨hu,hn,hN,ht⟩ := hq
      rcases ht with h | h | ⟨hi,hj,h | h⟩
      · exact Or.inl (Or.inr ⟨w,i,j,⟨hu,hn,hN,Or.inl h⟩,rfl⟩)
      · exact Or.inl (Or.inr ⟨w,i,j,⟨hu,hn,hN,Or.inr (Or.inl h)⟩,rfl⟩)
      · exact Or.inl (Or.inr ⟨w,i,j,⟨hu,hn,hN,Or.inr (Or.inr ⟨hi,hj,h⟩)⟩,rfl⟩)
      · subst i; subst j; exact Or.inr ((patch_physical w).mp h)
  · rintro ((hp | ⟨w,i,j,hq,rfl⟩) | he)
    · exact Or.inl hp
    · obtain ⟨hu,hn,hN,ht⟩ := hq
      refine Or.inr ⟨w,i,j,⟨hu,hn,hN,?_⟩,rfl⟩
      rcases ht with h | h | ⟨hi,hj,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hi,hj,Or.inl h⟩)
    · let w : Pt := (2*p.1,2*p.2)
      have hl : lift w 0 0 = p := by ext <;> simp [lift,w]
      have hp : patch w := (patch_physical w).mpr (hl ▸ he)
      obtain ⟨hu,hn,hN⟩ := patch_in_strip hp
      exact Or.inr ⟨w,0,0,⟨hu,hn,hN,Or.inr (Or.inr ⟨rfl,rfl,Or.inr hp⟩)⟩,hl.symm⟩

private theorem extra_disjoint : Disjoint {p : Pt | RefinedTileHeight.tile p} {p | extra p} := by
  apply Set.disjoint_left.mpr
  intro p hp he
  rcases he with ⟨he₁,he₂,he₃,he₄⟩
  rcases hp with hp | ⟨w,i,j,hq,rfl⟩
  · rcases hp.2.2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;> linarith
  · obtain ⟨⟨_,_,_,_⟩,_,_,ht⟩ := hq
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_,_⟩ <;>
      simp only [lift,n,a,Int.cast_zero,Int.cast_one] at * <;> linarith

private theorem extra_measurable : MeasurableSet {p : Pt | extra p} := by
  simp only [extra,Set.ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> fun_prop

private def strip (l r m k s t : ℝ) : Set Pt :=
  regionBetween (fun x => m*x+k) (fun x => s*x+t) (Ioc l r)

private theorem strip_area (l r m k s t : ℝ) (hlr : l ≤ r)
    (h : ∀ x ∈ Ioc l r, m*x+k ≤ s*x+t) :
    volume (strip l r m k s t) =
      ENNReal.ofReal ((s-m)*(r^2-l^2)/2 + (t-k)*(r-l)) := by
  have cf (u v : ℝ) : Continuous (fun x : ℝ => u*x+v) := by fun_prop
  change (volume.prod volume) (regionBetween _ _ _) = _
  rw [volume_regionBetween_eq_integral
      ((cf _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((cf _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc h]
  congr 1
  have diff : (fun x : ℝ => s*x+t)-(fun x => m*x+k) = (fun x => (s-m)*x+(t-k)) := by
    funext x; simp only [Pi.sub_apply]; ring
  rw [diff,← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_add
      ((show Continuous (fun x : ℝ => (s-m)*x) by fun_prop).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const_mul,
      integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private def firstStrip := strip (279/800) (301/800) (-2/5) (1279/2000) 0 (1/2)
private def middleStrip := strip (301/800) (83/216) (-1/5) (2257/4000) 0 (1/2)
private def lastStrip := strip (83/216) (2549/6240) (-1/5) (2257/4000) (-18/25) (233/300)

private theorem extra_strips : {p : Pt | extra p} = firstStrip ∪ (middleStrip ∪ lastStrip) := by
  ext p
  change extra p ↔ _ ∨ _ ∨ _
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    by_cases h : p.1 ≤ 301/800
    · left; change (_ < _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _
      repeat' first | apply And.intro | linarith
    · by_cases g : p.1 ≤ 83/216
      · right; left; change (_ < _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _
        repeat' first | apply And.intro | linarith
      · right; right; change (_ < _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _
        repeat' first | apply And.intro | linarith
  · rintro (⟨⟨h₁,h₂⟩,h₃,h₄⟩ | ⟨⟨h₁,h₂⟩,h₃,h₄⟩ | ⟨⟨h₁,h₂⟩,h₃,h₄⟩)
    all_goals dsimp [firstStrip,middleStrip,lastStrip] at *
              repeat' first | apply And.intro | linarith

private theorem measurable_strip (l r m k s t : ℝ) : MeasurableSet (strip l r m k s t) :=
  measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioc

private theorem extra_volume :
    volume {p : Pt | extra p} = ENNReal.ofReal (1342669/3369600000) := by
  have d₁ : Disjoint firstStrip (middleStrip ∪ lastStrip) := by
    apply Set.disjoint_left.mpr
    intro p hp h
    rcases h with h | h <;> linarith [hp.1.2,h.1.1]
  have d₂ : Disjoint middleStrip lastStrip := by
    apply Set.disjoint_left.mpr
    intro p hp h
    linarith [hp.1.2,h.1.1]
  rw [extra_strips,measure_union d₁ ((measurable_strip ..).union (measurable_strip ..)),
    measure_union d₂ (measurable_strip ..)]
  unfold firstStrip middleStrip lastStrip
  rw [strip_area _ _ _ _ _ _ (by norm_num) (by rintro x ⟨h,g⟩; linarith),
      strip_area _ _ _ _ _ _ (by norm_num) (by rintro x ⟨h,g⟩; linarith),
      strip_area _ _ _ _ _ _ (by norm_num) (by rintro x ⟨h,g⟩; linarith)]
  norm_num [← ENNReal.ofReal_add]

theorem volume_tile :
    volume {p : Pt | SevenTileHeight.tile p} = ENNReal.ofReal (17164320660371/58500000000000) := by
  rw [seven_set,measure_union extra_disjoint extra_measurable,RefinedTileArea.volume_tile,extra_volume]
  norm_num [← ENNReal.ofReal_add]

/-- The same physical set has the stated exact area and a globally measurable
bounded height with the ordinary squared-chord gain on every modular row. -/
theorem exact_area_and_admissible :
    volume {p : Pt | SevenTileHeight.tile p} = ENNReal.ofReal (17164320660371/58500000000000) ∧
    MeasurableSet {p : Pt | SevenTileHeight.tile p} ∧
    ∃ (h : Pt → ℝ) (B : ℝ), Measurable h ∧
      (∀ p, SevenTileHeight.tile p → 0 ≤ h p ∧ h p ≤ B) ∧
      (∀ x y z, SevenTileHeight.tile x → SevenTileHeight.tile y → SevenTileHeight.tile z →
        ModRow x y z → RefinedTileHeight.chord x z ≤ h x+h z-2*h y) :=
  ⟨volume_tile,SevenTileHeight.seven_polygon_admissible⟩

#print axioms volume_tile
#print axioms exact_area_and_admissible

end
end SevenTileArea
