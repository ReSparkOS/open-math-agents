import TorusHeight
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

namespace CircleHeightOptimum
open MeasureTheory
open scoped ENNReal

private theorem kernel_le (m : ℕ) [NeZero m] :
    (Finset.univ.filter (fun x : ZMod m => x+x=0)).card ≤ 2 := by
  classical
  let Q : Finset ℕ := {0,m/2}
  have inj : (Finset.univ.filter (fun x : ZMod m => x+x=0)).card ≤ Q.card := by
    apply Finset.card_le_card_of_injOn ZMod.val _ ((ZMod.val_injective m).injOn)
    intro x hx
    have eqn := congrArg ZMod.val (Finset.mem_filter.mp hx).2
    rw [ZMod.val_add] at eqn
    have v := ZMod.val_lt x
    rw [ZMod.val_zero] at eqn
    change x.val ∈ ({0,m/2} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases lt : x.val+x.val<m
    · rw [Nat.mod_eq_of_lt lt] at eqn
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eqn
      omega
  have bound : Q.card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
  omega

theorem cyclic_upper (m : ℕ) [NeZero m] {S : Finset (ZMod m)} {h : ZMod m → ℝ}
    (ok : TorusHeight.Height S h) : S.card ≤ m/2+1 := by
  have upper := TorusHeight.half_bound ok
  rw [ZMod.card] at upper
  have := kernel_le m
  omega

private theorem short_mod {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (he : a%m=b%m) : a=b ∨ (a=0 ∧ b=m) ∨ (a=m ∧ b=0) := by
  by_cases h₁ : a=m <;> by_cases h₂ : b=m
  · omega
  · rw [h₁,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at he
    omega
  · rw [h₂,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at he
    omega
  · rw [Nat.mod_eq_of_lt (by omega : a<m),Nat.mod_eq_of_lt (by omega : b<m)] at he
    exact Or.inl he

theorem cyclic_attained (m : ℕ) [NeZero m] :
    ∃ (S : Finset (ZMod m)) (h : ZMod m → ℝ),
      S.card=m/2+1 ∧ TorusHeight.Height S h := by
  classical
  let k := m/2
  let T := Finset.range (k+1)
  let S := T.image (fun j : ℕ => (j : ZMod m))
  let h (x : ZMod m) : ℝ := (2*(x.val : ℝ)-(k:ℝ))^2
  have mp := NeZero.pos m
  have km : k<m := by dsimp [k]; omega
  have size : S.card=k+1 := by
    have inj : Set.InjOn (fun j : ℕ => (j : ZMod m)) (↑T) := by
      intro a ha b hb eqn
      have al := Finset.mem_range.mp ha
      have bl := Finset.mem_range.mp hb
      have eqv := congrArg ZMod.val eqn
      simpa [ZMod.val_natCast_of_lt (by omega : a<m),ZMod.val_natCast_of_lt (by omega : b<m)] using eqv
    exact (Finset.card_image_iff.mpr inj).trans (Finset.card_range _)
  have small {x : ZMod m} (hx : x∈S) : x.val ≤ k := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have jl := Finset.mem_range.mp hj
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  refine ⟨S,h,size,?_⟩
  intro x hx y hy z hz eqn
  have ax := small hx
  have ay := small hy
  have az := small hz
  have kd : k+k ≤ m := by dsimp [k]; omega
  have ve := congrArg ZMod.val eqn
  simp only [ZMod.val_add] at ve
  rcases short_mod (by omega : x.val+z.val≤m) (by omega : y.val+y.val≤m) ve with a | ⟨a,b⟩ | ⟨a,b⟩
  · have ar : (x.val:ℝ)+z.val=(y.val:ℝ)+y.val := by exact_mod_cast a
    have yr : (y.val:ℝ)=((x.val:ℝ)+z.val)/2 := by linarith
    have ident : h x+h z-2*h y=2*((x.val:ℝ)-z.val)^2 := by dsimp [h]; rw [yr]; ring
    constructor
    · nlinarith [sq_nonneg ((x.val:ℝ)-z.val)]
    · intro ne
      have vn : (x.val:ℝ)≠(z.val:ℝ) := by exact_mod_cast fun e => ne (ZMod.val_injective m e)
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr vn)]
  · have xx : x.val=0 := by omega
    have zz : z.val=0 := by omega
    have yy : y.val=k := by omega
    have eqxz := (ZMod.val_injective m) (xx.trans zz.symm)
    refine ⟨?_,by simp [eqxz]⟩
    dsimp [h]; rw [xx,yy,zz]; push_cast; nlinarith
  · have xx : x.val=k := by omega
    have zz : z.val=k := by omega
    have yy : y.val=0 := by omega
    have eqxz := (ZMod.val_injective m) (xx.trans zz.symm)
    refine ⟨?_,by simp [eqxz]⟩
    dsimp [h]; rw [xx,yy,zz]; push_cast; nlinarith

def SetHeight {G : Type*} [AddCommGroup G] (S : Set G) (h : G → ℝ) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ z∈S, x+z=y+y →
    2*h y ≤ h x+h z ∧ (x≠z → 2*h y<h x+h z)

private theorem grid_average (m : ℕ) [NeZero m] {S : Set UnitAddCircle}
    (meas : MeasurableSet S) {h : UnitAddCircle → ℝ} (ok : SetHeight S h) :
    (m : ℝ≥0∞)*volume S ≤ (m/2+1 : ℕ) := by
  classical
  let e : ZMod m →+ UnitAddCircle := ZMod.toAddCircle
  let f := S.indicator (1 : UnitAddCircle → ℝ≥0∞)
  have fm : Measurable f := measurable_one.indicator meas
  have point (t : UnitAddCircle) : ∑ j : ZMod m, f (e j+t) ≤ (m/2+1 : ℕ) := by
    let D := Finset.univ.filter (fun j : ZMod m => e j+t ∈ S)
    have okD : TorusHeight.Height D (fun j => h (e j+t)) := by
      intro x hx y hy z hz eqn
      have eq' := congrArg e eqn
      simp only [map_add] at eq'
      have step := ok _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2
        _ (Finset.mem_filter.mp hz).2 (by abel_nf at eq' ⊢; grind)
      exact ⟨step.1, fun ne => step.2 (fun q => ne ((ZMod.toAddCircle_injective m) (add_right_cancel q)))⟩
    have bd := cyclic_upper m okD
    simpa [f,Set.indicator,Pi.one_apply,Finset.sum_boole,D] using (show (D.card:ℝ≥0∞) ≤ (m/2+1:ℕ) by exact_mod_cast bd)
  have integrated := lintegral_mono (μ := (volume : Measure UnitAddCircle)) point
  rw [lintegral_finsetSum (f := fun (j : ZMod m) (t : UnitAddCircle) => f (e j+t))
    Finset.univ (fun j _ => fm.comp (measurable_const_add (e j)))] at integrated
  simp_rw [lintegral_add_left_eq_self f, show (∫⁻ t, f t) = volume S from lintegral_indicator_one meas] at integrated
  simpa [ZMod.card,nsmul_eq_mul] using integrated

theorem circle_upper {S : Set UnitAddCircle} (meas : MeasurableSet S)
    {h : UnitAddCircle → ℝ} (ok : SetHeight S h) : volume.real S ≤ 1/2 := by
  by_contra! above
  have pos : 0<2*volume.real S-1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*volume.real S-1))
  let m := 2*(k+1)
  have : NeZero m := ⟨by dsimp [m]; omega⟩
  have e := ENNReal.toReal_mono (by finiteness) (grid_average m meas ok)
  have divm : m/2=k+1 := by dsimp [m]; omega
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,divm] at e
  change (m:ℝ)*volume.real S ≤ _ at e
  have more := (div_lt_iff₀ pos).mp hk
  dsimp [m] at e
  push_cast at e
  nlinarith

theorem circle_upper_completed {S : Set UnitAddCircle} (meas : NullMeasurableSet S volume)
    {h : UnitAddCircle → ℝ} (ok : SetHeight S h) : volume.real S ≤ 1/2 := by
  obtain ⟨T, sub, hm, ae⟩ := meas.exists_measurable_subset_ae_eq
  have ht : SetHeight T h := fun x hx y hy z hz eqn => ok x (sub hx) y (sub hy) z (sub hz) eqn
  simpa only [measureReal_def, measure_congr ae] using circle_upper hm ht

noncomputable def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 0 x).val
noncomputable def semicircle : Set UnitAddCircle := {x | rep x≤1/2}

private theorem rep_coe {x : ℝ} (hx : x∈Set.Ioc 0 (0+1:ℝ)) :
    rep (x : UnitAddCircle)=x := by simp [rep,AddCircle.equivIoc_coe_eq hx]

theorem semicircle_measurable : MeasurableSet semicircle := by
  have r : Measurable rep := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  exact measurableSet_le r measurable_const

theorem semicircle_volume : volume.real semicircle = 1/2 := by
  have eqn := AddCircle.add_projection_respects_measure 1 0 semicircle_measurable
  have sets : QuotientAddGroup.mk ⁻¹' semicircle ∩ Set.Ioc 0 (0+1:ℝ) = Set.Ioc 0 (1/2:ℝ) := by
    ext x
    change (rep (x:UnitAddCircle) ≤ 1/2 ∧ 0<x ∧ x≤0+1) ↔ 0<x ∧ x≤1/2
    constructor
    · rintro ⟨r,lo,hi⟩
      rw [rep_coe ⟨lo,hi⟩] at r
      exact ⟨lo,r⟩
    · rintro ⟨lo,hi⟩
      have top : x≤0+1 := by linarith
      rw [rep_coe ⟨lo,top⟩]
      exact ⟨hi,lo,top⟩
  rw [measureReal_def,eqn,sets,Real.volume_Ioc]
  norm_num

theorem semicircle_squared_gap {x y z : UnitAddCircle} (hx : x∈semicircle)
    (hy : y∈semicircle) (hz : z∈semicircle) (mid : x+z=y+y) :
    2*(rep x)^2+2*(rep z)^2-2*(2*(rep y)^2)=(rep x-rep z)^2 := by
  have repr (a : UnitAddCircle) : ((rep a : ℝ) : UnitAddCircle)=a :=
    (AddCircle.equivIoc 1 0).symm_apply_apply a
  have range (a : UnitAddCircle) : 0<rep a := (AddCircle.equivIoc 1 0 a).property.1
  change rep x≤1/2 at hx
  change rep y≤1/2 at hy
  change rep z≤1/2 at hz
  have eqcast : (((rep x+rep z : ℝ)) : UnitAddCircle)=((rep y+rep y:ℝ):UnitAddCircle) := by
    simp only [AddCircle.coe_add,repr]; exact mid
  have sum_eq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=1) (a:=0)
    (show rep x+rep z∈Set.Ioc 0 (0+1:ℝ) by constructor <;> linarith [range x,range z])
    (show rep y+rep y∈Set.Ioc 0 (0+1:ℝ) by constructor <;> linarith [range y])).mp eqcast
  have yr : rep y=(rep x+rep z)/2 := by linarith
  rw [yr]; ring

theorem semicircle_attained : SetHeight semicircle (fun x => 2*(rep x)^2) := by
  intro x hx y hy z hz mid
  have gap := semicircle_squared_gap hx hy hz mid
  dsimp only
  constructor
  · nlinarith [sq_nonneg (rep x-rep z)]
  · intro ne
    have vn : rep x≠rep z := fun eqr => ne ((AddCircle.equivIoc 1 0).injective (Subtype.ext eqr))
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr vn)]

#print axioms cyclic_upper
#print axioms cyclic_attained
#print axioms circle_upper
#print axioms circle_upper_completed
#print axioms semicircle_volume
#print axioms semicircle_squared_gap
#print axioms semicircle_attained
end CircleHeightOptimum
