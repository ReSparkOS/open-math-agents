import FlatZeroReturnPaths
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact gap and physical Lebesgue area cost between the ordered-height
obstruction and the score cutoff on the given open strip. -/
namespace FlatZeroFloorGap
open FlatCornerGeometry FlatCornerTile FlatZeroReturnPaths Set MeasureTheory
noncomputable section

def lower (x : ℝ) : ℝ := roof (x/2)*(pole-x)/(pole-x/2)
def upper (x : ℝ) : ℝ := (1+ε)*roof (x/2)*(C-x)/(C-x/2)

theorem gap {x : ℝ} (hx : 0≤x) (hX : x≤1/2) : upper x-lower x<3*ε := by
  let s := x/2
  let m := roof s
  have sb : s≤1/4 := by dsimp [s]; linarith
  have cp : 33/100<C-s := by unfold C ε; linarith
  have kp : 33/100<pole-s := by unfold pole ξ ε; linarith
  have dc : 0<C-s := by linarith
  have dk : 0<pole-s := by linarith
  have hi : m≤3/8 := (min_le_right _ _).trans (min_le_left _ _)
  have lo : 0≤m := by
    unfold m roof shoulder
    exact le_min (by linarith) (le_min (by norm_num) ((by norm_num : 0≤(1/4:ℝ)).trans (le_max_left _ _)))
  have ratio : (C-x)/(C-s)≤1 := (div_le_one dc).mpr (by dsimp [s]; linarith)
  have id : upper x-lower x=m*(ε*((C-x)/(C-s))+3*ε*(x-s)/((C-s)*(pole-s))) := by
    change (1+ε)*m*(C-x)/(C-s)-m*(pole-x)/(pole-s)=_
    field_simp [dc.ne',dk.ne']
    unfold C pole ξ ε
    ring
  have prod : (33/100:ℝ)*(33/100)≤(C-s)*(pole-s) :=
    mul_le_mul cp.le kp.le (by norm_num) dc.le
  have first := mul_le_mul_of_nonneg_left ratio (by norm_num [ε] : 0≤ε)
  rw [id]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show ε*((C-x)/(C-s))+3*ε*(x-s)/((C-s)*(pole-s)) ≤
      ε+(3*ε/4)/((33/100)*(33/100)) from by
        have prod' := mul_le_mul_of_nonneg_right prod (by norm_num [ε] : 0≤(3*ε/4)/((33/100)*(33/100)))
        have h : 3*ε*(x-s)/((C-s)*(pole-s)) ≤ (3*ε/4)/((33/100)*(33/100)) := by
          apply (div_le_iff₀ (mul_pos dc dk)).mpr
          have q : x-s≤1/4 := by dsimp [s]; linarith
          unfold ε at *; linarith only [q,prod']
        linarith only [first,h]) lo)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi (by norm_num [ε])) (by norm_num [ε]))

theorem exceptional_width : (1/2:ℝ)-6*pole/7=24*ε/7 := by norm_num [pole,ξ,ε]
theorem area_arithmetic : ((1/2:ℝ)*(3*ε)+(1/2-6*pole/7)*(3/8))/4=39*ε/56 := by
  rw [exceptional_width]; ring

private def band (l r : ℝ) (f : ℝ → ℝ) (d : ℝ) : Set (ℝ×ℝ) :=
  {p | p.1∈Icc l r ∧ p.2∈Icc (f p.1) (f p.1+d)}

private theorem volume_band (l r : ℝ) (f : ℝ → ℝ) (d : ℝ)
    (hm : Measurable f) (hd : 0≤d) :
    volume (band l r f d)=ENNReal.ofReal (d*(r-l)) := by
  have h : MeasurableSet (band l r f d) := by
    change MeasurableSet ({p : ℝ×ℝ | p.1∈Icc l r} ∩
      ({p : ℝ×ℝ | f p.1 ≤ p.2} ∩ {p : ℝ×ℝ | p.2 ≤ f p.1+d}))
    exact (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le (hm.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd ((hm.comp measurable_fst).add_const d)))
  change (volume.prod volume) (band l r f d)=_
  rw [Measure.prod_apply h]
  have fibers (x : ℝ) : volume (Prod.mk x ⁻¹' band l r f d) =
      (Icc l r).indicator (fun _ : ℝ => ENNReal.ofReal d) x := by
    by_cases hit : x∈Icc l r
    · rw [Set.indicator_of_mem hit]
      have e : Prod.mk x ⁻¹' band l r f d=Icc (f x) (f x+d) := by
        ext y; change (_ ∧ _) ↔ _; simp [hit]
      rw [e,Real.volume_Icc]; simp
    · rw [Set.indicator_of_notMem hit]
      have e : Prod.mk x ⁻¹' band l r f d=∅ := by
        ext y; change (_ ∧ _) ↔ False; simp [hit]
      rw [e,measure_empty]
  simp_rw [fibers]
  rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,ENNReal.ofReal_mul hd]

private def ordinaryFloor (z : ℝ) := (17/12+lower (1-2*z))/2-z
private def simpleFloor (z : ℝ) := 17/24-z

/-- This statement applies to arbitrary subsets, even without measurability.
The premise is precisely that the ordered-height obstruction holds on the
nonexceptional abscissas and every extra point misses the established score. -/
theorem physical_area {E : Set Pt}
    (rule : ∀ p∈E, ∃ x y : ℝ, strip (base (x,y)) ∧
      p=lift (base (x,y)) 0 0 ∧ ¬scorePatch (base (x,y)) ∧
      (7*x<6*pole → roof (x/2)*(pole-x)≤y*(pole-x/2))) :
    volume E ≤ ENNReal.ofReal (39*ε/56) := by
  let main := band (1/4) (1/2) ordinaryFloor (3*ε/2)
  let edge := band (1/4) (1/2-3*pole/7) simpleFloor (3/16)
  have sub : E⊆main∪edge := by
    intro p hp
    obtain ⟨x,y,strip',rfl,outside,paid⟩ := rule p hp
    obtain ⟨hx,hX,hy,hY,_,_⟩ := (strip_base _).1 strip'
    change 0<x at hx
    change x<1/2 at hX
    change ε<y at hy
    change y<3/8 at hY
    have cx : 0<C-x/2 := by unfold C ε; linarith
    have kx : 0<pole-x/2 := by unfold pole ξ ε; linarith
    have xu : y≤upper x := by
      unfold upper; apply (le_div_iff₀ cx).mpr
      have ab : a (base (x,y))=x := by dsimp [a,RefinedRowGeometry.a,base]; ring
      have nb : n (base (x,y))=y := by dsimp [n,base]; ring
      rw [scorePatch,ab,nb] at outside
      exact le_of_not_gt outside
    by_cases before : 7*x<6*pole
    · left
      have xl : lower x≤y := (div_le_iff₀ kx).mpr (paid before)
      have yy := gap hx.le hX.le
      change (lift (base (x,y)) 0 0).1 ∈ Icc (1/4) (1/2) ∧
        (lift (base (x,y)) 0 0).2 ∈ Icc (ordinaryFloor (lift (base (x,y)) 0 0).1) _
      simp only [lift,RefinedRowGeometry.lift,base,Int.cast_zero,add_zero,ordinaryFloor]
      rw [show 1-2*((1-x)/2)=x by ring]
      exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith only [xl,xu,yy]⟩
    · right
      change (lift (base (x,y)) 0 0).1 ∈ Icc (1/4) (1/2-3*pole/7) ∧
        (lift (base (x,y)) 0 0).2 ∈ Icc (simpleFloor _) _
      simp only [lift,RefinedRowGeometry.lift,base,Int.cast_zero,add_zero,simpleFloor]
      exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith [show 0<ε by norm_num [ε]]⟩
  have hm : Measurable ordinaryFloor := by unfold ordinaryFloor lower roof shoulder; fun_prop
  have he : Measurable simpleFloor := by unfold simpleFloor; fun_prop
  calc
    volume E ≤ volume (main∪edge) := measure_mono sub
    _ ≤ volume main+volume edge := measure_union_le _ _
    _ = _ := by
      rw [show volume main=_ from volume_band _ _ _ _ hm (by norm_num [ε]),
        show volume edge=_ from volume_band _ _ _ _ he (by norm_num)]
      norm_num [pole,ξ,ε]
      rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

#print axioms gap
#print axioms physical_area
end
end FlatZeroFloorGap
