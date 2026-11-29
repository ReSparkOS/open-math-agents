import RefinedTileHeight
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Lebesgue area of the six physical polygons in the refined tile. -/
namespace RefinedTileArea

open Set MeasureTheory RefinedRowGeometry
noncomputable section

private structure Strip where
  l : ℝ
  r : ℝ
  lowSlope : ℝ
  lowConst : ℝ
  highSlope : ℝ
  highConst : ℝ

private def Strip.axis (t : Strip) (closed : Bool) : Set ℝ :=
  if closed then Icc t.l t.r else Ioo t.l t.r
private def Strip.region (t : Strip) (closed : Bool) : Set Pt :=
  regionBetween (fun x => t.lowSlope*x+t.lowConst)
    (fun x => t.highSlope*x+t.highConst) (t.axis closed)
private def Strip.area (t : Strip) : ℝ :=
  (t.highSlope-t.lowSlope)*(t.r^2-t.l^2)/2 +
    (t.highConst-t.lowConst)*(t.r-t.l)
private def Strip.valid (t : Strip) : Prop :=
  t.l ≤ t.r ∧ ∀ x ∈ Icc t.l t.r, t.lowSlope*x+t.lowConst ≤ t.highSlope*x+t.highConst

private theorem measurable_region (t : Strip) (c : Bool) : MeasurableSet (t.region c) := by
  apply measurableSet_regionBetween (by fun_prop) (by fun_prop)
  cases c <;> simp [Strip.axis]

private theorem strip_volume (t : Strip) (c : Bool) (h : t.valid) :
    volume (t.region c) = ENNReal.ofReal t.area := by
  have hs : t.axis c ⊆ Icc t.l t.r := by
    cases c <;> simp [Strip.axis,Ioo_subset_Icc_self]
  have hm : MeasurableSet (t.axis c) := by cases c <;> simp [Strip.axis]
  have cf (m k : ℝ) : Continuous (fun x : ℝ => m*x+k) := by fun_prop
  change (volume.prod volume) (regionBetween _ _ _) = _
  rw [volume_regionBetween_eq_integral
        ((cf _ _).integrableOn_Icc.mono_set hs) ((cf _ _).integrableOn_Icc.mono_set hs) hm
        (fun x hx => h.2 x (hs hx))]
  congr 1
  have diff : (fun x : ℝ => t.highSlope*x+t.highConst) -
      (fun x : ℝ => t.lowSlope*x+t.lowConst) =
      fun x : ℝ => (t.highSlope-t.lowSlope)*x+(t.highConst-t.lowConst) := by
    funext x; simp only [Pi.sub_apply]; ring
  rw [diff]
  have interval (f : ℝ → ℝ) : (∫ x in t.axis c, f x) = ∫ x in t.l..t.r, f x := by
    rw [intervalIntegral.integral_of_le h.1]
    cases c
    · exact integral_Ioc_eq_integral_Ioo.symm
    · exact integral_Icc_eq_integral_Ioc
  rw [interval,intervalIntegral.integral_add
      ((show Continuous (fun x : ℝ => (t.highSlope-t.lowSlope)*x) by fun_prop).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul,Strip.area]
  ring

private def covered (c : Bool) : List Strip → Set Pt
  | [] => ∅
  | t::ts => t.region c ∪ covered c ts

private theorem covered_measurable (c : Bool) (ts : List Strip) : MeasurableSet (covered c ts) := by
  induction ts with
  | nil => exact MeasurableSet.empty
  | cons t ts ih => exact (measurable_region t c).union ih

private theorem disjoint_covered (t : Strip) (ts : List Strip)
    (h : ∀ u ∈ ts, Disjoint (t.region false) (u.region false)) :
    Disjoint (t.region false) (covered false ts) := by
  induction ts with
  | nil => simp [covered]
  | cons u us ih =>
    exact Set.disjoint_union_right.mpr ⟨h u (by simp),ih (fun v hv => h v (by simp [hv]))⟩

private def total : List Strip → ENNReal
  | [] => 0
  | t::ts => ENNReal.ofReal t.area + total ts

private theorem inner_volume (ts : List Strip) (hv : ∀ t ∈ ts, t.valid)
    (hd : ts.Pairwise (fun t u => Disjoint (t.region false) (u.region false))) :
    volume (covered false ts) = total ts := by
  induction ts with
  | nil => simp [covered,total]
  | cons t ts ih =>
    rw [List.pairwise_cons] at hd
    rw [covered,total,measure_union (disjoint_covered t ts hd.1) (covered_measurable ..),
      strip_volume t false (hv t (by simp)),ih (fun u hu => hv u (by simp [hu])) hd.2]

private theorem outer_volume (ts : List Strip) (hv : ∀ t ∈ ts, t.valid) :
    volume (covered true ts) ≤ total ts := by
  induction ts with
  | nil => simp [covered,total]
  | cons t ts ih =>
    exact (measure_union_le _ _).trans (add_le_add (strip_volume t true (hv t (by simp))).le
      (ih (fun u hu => hv u (by simp [hu]))))

private theorem part_covered {t : Strip} {p : Pt} (c : Bool) (ts : List Strip)
    (ht : t ∈ ts) (hp : p ∈ t.region c) : p ∈ covered c ts := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact Or.inl hp
    · exact Or.inr (ih h)

-- Physical vertical trapezoids, in pairs for low, right, left, 10, 01, and 00.
private def lowL : Strip := ⟨1/2, 2/3, (-1), 2/3, (-1), 7/6⟩
private def lowR : Strip := ⟨2/3, 1, 0, 0, (-1), 7/6⟩
private def rightL : Strip := ⟨2000003/3000000, 3/4, (-1), 3500003/3000000, 0, 1/2⟩
private def rightR : Strip := ⟨3/4, 1, (-1), 3500003/3000000, (-1), 5/4⟩
private def leftL : Strip := ⟨250001/1000000, 1/3, (-2), 1500001/1000000, (-1), 5/4⟩
private def leftR : Strip := ⟨1/3, 1/2, (-1), 3500003/3000000, (-1), 5/4⟩
private def tenL : Strip := ⟨90001/120000, 11/12, (-1), 150001/120000, 0, 1/2⟩
private def tenR : Strip := ⟨11/12, 1, (-1), 150001/120000, (-1), 17/12⟩
private def oneL : Strip := ⟨30001/120000, 5/12, (-1), 150001/120000, 0, 1⟩
private def oneR : Strip := ⟨5/12, 1/2, (-1), 150001/120000, (-1), 17/12⟩
private def zeroL : Strip := ⟨83/216, 5/12, (-18/25), 233/300, 0, 1/2⟩
private def zeroR : Strip := ⟨5/12, 99/200, (-18/25), 233/300, (-1), 11/12⟩
private def strips : List Strip := [lowL, lowR, rightL, rightR, leftL, leftR, tenL, tenR, oneL, oneR, zeroL, zeroR]

private theorem strip_validity : ∀ t ∈ strips, t.valid := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨by norm_num [lowL,lowR,rightL,rightR,leftL,leftR,tenL,tenR,oneL,oneR,zeroL,zeroR],?_⟩
  all_goals intro x hx; rcases hx with ⟨hl,hr⟩
            dsimp [lowL,lowR,rightL,rightR,leftL,leftR,tenL,tenR,oneL,oneR,zeroL,zeroR] at *; linarith

private theorem strip_disjointness :
    strips.Pairwise (fun t u => Disjoint (t.region false) (u.region false)) := by
  simp [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply Set.disjoint_left.mpr
            intro p hs ht
            rcases hs with ⟨⟨hl,hr⟩,hb,hu⟩
            rcases ht with ⟨⟨hl',hr'⟩,hb',hu'⟩
            dsimp [lowL,lowR,rightL,rightR,leftL,leftR,tenL,tenR,oneL,oneR,zeroL,zeroR] at *
            linarith

private theorem total_exact :
    total strips = ENNReal.ofReal (11866853377853 / 40500000000000) := by
  norm_num [strips,total,Strip.area,lowL,lowR,rightL,rightR,leftL,leftR,tenL,tenR,oneL,oneR,zeroL,zeroR,← ENNReal.ofReal_add]

private def lowPoly (p : Pt) : Prop :=
  2/3 < p.1+p.2 ∧ 0 < p.2 ∧ p.1 < 1 ∧ p.1+p.2 < 7/6 ∧ 1/2 < p.1
private def rightPoly (p : Pt) : Prop :=
  3500003/3000000 < p.1+p.2 ∧ p.1 < 1 ∧ p.1+p.2 < 5/4 ∧ p.2 < 1/2
private def leftPoly (p : Pt) : Prop :=
  1500001/1000000 < 2*p.1+p.2 ∧ 3500003/3000000 < p.1+p.2 ∧ p.1 < 1/2 ∧ p.1+p.2 < 5/4
private def tenPoly (p : Pt) : Prop :=
  150001/120000 < p.1+p.2 ∧ p.1 < 1 ∧ p.1+p.2 < 17/12 ∧ p.2 < 1/2
private def onePoly (p : Pt) : Prop :=
  150001/120000 < p.1+p.2 ∧ p.1 < 1/2 ∧ p.1+p.2 < 17/12 ∧ p.2 < 1
private def zeroPoly (p : Pt) : Prop :=
  233/12 < 18*p.1+25*p.2 ∧ p.1 < 99/200 ∧ p.1+p.2 < 11/12 ∧ p.2 < 1/2

private def physical (p : Pt) : Prop :=
  lowPoly p ∨ rightPoly p ∨ leftPoly p ∨ tenPoly p ∨ onePoly p ∨ zeroPoly p

private theorem tile_to_physical {p : Pt} (h : RefinedTileHeight.tile p) : physical p := by
  rcases h with ⟨hu,hcap,ht⟩ | ⟨w,i,j,hq,rfl⟩
  · rcases hu with ⟨_,_,_,_⟩
    rcases ht with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩
    · apply Or.inl; repeat' first | apply And.intro | linarith
    · apply Or.inr ∘ Or.inl; repeat' first | apply And.intro | linarith
    · apply Or.inr ∘ Or.inr ∘ Or.inl; repeat' first | apply And.intro | linarith
  · rcases hq with ⟨⟨_,_,_,_⟩,hn,hN, tags⟩
    rcases tags with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_,_⟩
    · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
      simp only [tenPoly,lift,Int.cast_zero,Int.cast_one]; unfold n at *
      repeat' first | apply And.intro | linarith
    · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
      simp only [onePoly,lift,Int.cast_zero,Int.cast_one]; unfold n at *
      repeat' first | apply And.intro | linarith
    · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
      simp only [zeroPoly,lift,Int.cast_zero]; simp only [n,a] at *
      repeat' first | apply And.intro | linarith

private theorem physical_to_tile {p : Pt} (h : physical p) : RefinedTileHeight.tile p := by
  rcases h with h | h | h | h | h | h
  · rcases h with ⟨h0,h1,h2,h3,h4⟩
    left; refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,?_⟩
    apply Or.inl; repeat' first | apply And.intro | linarith
  · rcases h with ⟨h0,h1,h2,h3⟩
    left; refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,?_⟩
    apply Or.inr ∘ Or.inl; repeat' first | apply And.intro | linarith
  · rcases h with ⟨h0,h1,h2,h3⟩
    left; refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,?_⟩
    apply Or.inr ∘ Or.inr; repeat' first | apply And.intro | linarith
  · rcases h with ⟨h0,h1,h2,h3⟩
    right; refine ⟨(2*p.1-1,2*p.2-0),1,0,?_,?_⟩
    · unfold Q unitOpen a n; dsimp only
      refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith,?_⟩
      exact Or.inl ⟨rfl,rfl⟩
    · ext <;> simp [lift]
  · rcases h with ⟨h0,h1,h2,h3⟩
    right; refine ⟨(2*p.1-0,2*p.2-1),0,1,?_,?_⟩
    · unfold Q unitOpen a n; dsimp only
      refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith,?_⟩
      exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · ext <;> simp [lift]
  · rcases h with ⟨h0,h1,h2,h3⟩
    right; refine ⟨(2*p.1-0,2*p.2-0),0,0,?_,?_⟩
    · unfold Q unitOpen a n; dsimp only
      refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith,?_⟩
      exact Or.inr (Or.inr ⟨rfl,rfl,by linarith,by linarith⟩)
    · ext <;> simp [lift]

private theorem inner_subset : covered false strips ⊆ {p | RefinedTileHeight.tile p} := by
  intro p hp
  apply physical_to_tile
  simp only [strips,covered,mem_union,notMem_empty,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · apply Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [lowL] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [lowR] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [rightL] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [rightR] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [leftL] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [leftR] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [tenL] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [tenR] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [oneL] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [oneR] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [zeroL] at *
    repeat' first | apply And.intro | linarith
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    rcases hp with ⟨⟨h1,h2⟩,h3,h4⟩; dsimp [zeroR] at *
    repeat' first | apply And.intro | linarith

private theorem outer_superset : {p | RefinedTileHeight.tile p} ⊆ covered true strips := by
  intro p hp
  rcases tile_to_physical hp with hp | hp | hp | hp | hp | hp
  · rcases hp with ⟨h0,h1,h2,h3,h4⟩
    rcases le_total p.1 (2/3) with h | h
    · apply part_covered true strips (t:=lowL) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [lowL]
      repeat' first | apply And.intro | linarith
    · apply part_covered true strips (t:=lowR) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [lowR]
      repeat' first | apply And.intro | linarith
  · rcases hp with ⟨h0,h1,h2,h3⟩
    rcases le_total p.1 (3/4) with h | h
    · apply part_covered true strips (t:=rightL) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [rightL]
      repeat' first | apply And.intro | linarith
    · apply part_covered true strips (t:=rightR) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [rightR]
      repeat' first | apply And.intro | linarith
  · rcases hp with ⟨h0,h1,h2,h3⟩
    rcases le_total p.1 (1/3) with h | h
    · apply part_covered true strips (t:=leftL) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [leftL]
      repeat' first | apply And.intro | linarith
    · apply part_covered true strips (t:=leftR) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [leftR]
      repeat' first | apply And.intro | linarith
  · rcases hp with ⟨h0,h1,h2,h3⟩
    rcases le_total p.1 (11/12) with h | h
    · apply part_covered true strips (t:=tenL) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [tenL]
      repeat' first | apply And.intro | linarith
    · apply part_covered true strips (t:=tenR) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [tenR]
      repeat' first | apply And.intro | linarith
  · rcases hp with ⟨h0,h1,h2,h3⟩
    rcases le_total p.1 (5/12) with h | h
    · apply part_covered true strips (t:=oneL) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [oneL]
      repeat' first | apply And.intro | linarith
    · apply part_covered true strips (t:=oneR) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [oneR]
      repeat' first | apply And.intro | linarith
  · rcases hp with ⟨h0,h1,h2,h3⟩
    rcases le_total p.1 (5/12) with h | h
    · apply part_covered true strips (t:=zeroL) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [zeroL]
      repeat' first | apply And.intro | linarith
    · apply part_covered true strips (t:=zeroR) (by simp [strips])
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ < _ ∧ _ < _; dsimp [zeroR]
      repeat' first | apply And.intro | linarith

/-- The physical planar set has this exact two-dimensional Lebesgue measure. -/
theorem volume_tile :
    volume {p : Pt | RefinedTileHeight.tile p} =
      ENNReal.ofReal (11866853377853/40500000000000) := by
  apply le_antisymm
  · exact (measure_mono outer_superset).trans ((outer_volume strips strip_validity).trans_eq total_exact)
  · exact ((inner_volume strips strip_validity strip_disjointness).trans total_exact).symm.le.trans
      (measure_mono inner_subset)

theorem volume_tile_gt :
    ENNReal.ofReal (7/24) < volume {p : Pt | RefinedTileHeight.tile p} := by
  rw [volume_tile]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

#print axioms volume_tile
#print axioms volume_tile_gt

end
end RefinedTileArea
