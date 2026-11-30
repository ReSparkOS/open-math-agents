import PlanarSectionAverage

/-! Conditional 21 × 21 section bound. The two finite strict-height capacities
are theorem hypotheses; Haar averaging and the nine-layer argument are proved here. -/
namespace PlanarLayerDeficit
open MeasureTheory PlanarSectionAverage
open scoped ENNReal

abbrev Tag := ZMod 3 × ZMod 3
abbrev Seven := ZMod 7 × ZMod 7
abbrev Grid := Tag × Seven

inductive Direction | horizontal | vertical | diagonal | antidiagonal

def along : Direction → ZMod 3 → Tag
  | .horizontal, j => (j,0)
  | .vertical, j => (0,j)
  | .diagonal, j => (j,j)
  | .antidiagonal, j => (j,-j)

private theorem sum3 (f : ZMod 3 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 := by
  have u : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [u,Finset.sum_insert (by decide : (0:ZMod 3) ∉ ({1,2} : Finset _)),
    Finset.sum_insert (by decide : (1:ZMod 3) ∉ ({2} : Finset _)),Finset.sum_singleton,add_assoc]

/-- Nine layer sizes at most 19, with every affine line of size at most 55,
have total size at most 163. The four directions give the twelve lines. -/
theorem nine_layer_bound (n : Tag → ℕ) (layer : ∀ z, n z ≤ 19)
    (line : ∀ z d, (∑ j, n (z + along d j)) ≤ 55) :
    (∑ z, n z) ≤ 163 := by
  classical
  by_cases small : ∀ z, n z ≤ 18
  · have s := Finset.sum_le_sum (s := Finset.univ) (fun z _ => small z)
    have m : Fintype.card Tag = 9 := by simp [Tag, Fintype.card_prod, ZMod.card]
    calc (∑ z, n z) ≤ ∑ _ : Tag, 18 := s
         _ ≤ 163 := by simp [m]
  push Not at small
  obtain ⟨z,hz⟩ := small
  have nz : n z = 19 := by have := layer z; omega
  let f (i : Tag) := n (z+i)
  have hzero : f (0,0) = 19 := by change n (z+(0:Tag))=19; simpa using nz
  have transl : (∑ i, f i) = ∑ i, n i := Equiv.sum_comp (Equiv.addLeft z) n
  rw [← transl, Fintype.sum_prod_type]
  have lines (d : Direction) : (∑ j, f (along d j)) ≤ 55 := line z d
  have A := lines .horizontal
  have B := lines .vertical
  have C := lines .diagonal
  have D := lines .antidiagonal
  have n1 : -(1:ZMod 3)=2 := by decide
  have n2 : -(2:ZMod 3)=1 := by decide
  simp only [sum3,along,neg_zero,n1,n2] at A B C D ⊢
  omega

#print axioms nine_layer_bound
private theorem pullback {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    [Fintype A] (D : Finset G) (h : G → ℝ) (ok : StrictHeight (D : Set G) h)
    (p : A →+ G) (hp : Function.Injective p) (t : G) :
    StrictHeight {x : A | p x + t ∈ D} (fun x => h (p x+t)) := by
  intro x hx y hy z hz eq ne
  apply ok _ hx _ hy _ hz
  · have mid := congrArg p eq
    simp only [map_add] at mid
    calc
      _ = (p x + p z) + (t + t) := by abel
      _ = (p y + p y) + (t + t) := by rw [mid]
      _ = _ := by abel
  · exact fun e => ne (hp (add_right_cancel e))

private def horizontalLayer : Seven →+ Grid where
  toFun b := (0,b)
  map_zero' := rfl
  map_add' _ _ := by simp

private def tripleLayer (d : Direction) : (ZMod 3 × Seven) →+ Grid where
  toFun p := (along d p.1,p.2)
  map_zero' := by cases d <;> decide
  map_add' x y := by cases d <;> simp [along,Prod.add_def,add_comm]

private theorem tripleLayer_inj (d : Direction) : Function.Injective (tripleLayer d) := by
  intro x y eq
  have e := congrArg Prod.fst eq
  apply Prod.ext
  · cases d <;> simp [tripleLayer,along] at e <;> tauto
  · exact congrArg (fun p : Grid => p.2) eq

private theorem split_card {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (D : Finset (A × B)) :
    D.card = ∑ a, ((Finset.univ : Finset B).filter (fun b => (a,b) ∈ D)).card := by
  classical
  have eq := Fintype.sum_prod_type (f := fun p : A × B => if p ∈ D then 1 else (0:ℕ))
  simpa only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
    Finset.univ_inter] using eq

/-- The finite part of the certificate, from exactly the two input capacities. -/
theorem grid_capacity
    (F1 : ∀ (S : Finset Seven) (h : Seven → ℝ), StrictHeight (S : Set Seven) h → S.card ≤ 19)
    (F2 : ∀ (S : Finset (ZMod 3 × Seven)) (h : (ZMod 3 × Seven) → ℝ),
      StrictHeight (S : Set (ZMod 3 × Seven)) h → S.card ≤ 55)
    (D : Finset Grid) (h : Grid → ℝ) (ok : StrictHeight (D : Set Grid) h) :
    D.card ≤ 163 := by
  classical
  let n (z : Tag) := (Finset.univ.filter (fun b : Seven => (z,b) ∈ D)).card
  rw [split_card D]
  refine nine_layer_bound n ?_ ?_
  · intro z
    have e : Function.Injective horizontalLayer := fun _ _ eq => congrArg (fun p : Grid => p.2) eq
    have p := pullback D h ok horizontalLayer e (z,0)
    apply F1 _ (fun b => h (horizontalLayer b + (z,0)))
    simpa [horizontalLayer] using p
  · intro z d
    let S := Finset.univ.filter (fun p : ZMod 3 × Seven => (z+along d p.1,p.2) ∈ D)
    have p := pullback D h ok (tripleLayer d) (tripleLayer_inj d) (z,0)
    have good : StrictHeight (S : Set (ZMod 3 × Seven)) (fun p => h (tripleLayer d p+(z,0))) := by
      simpa [S,tripleLayer,Prod.add_def,add_comm] using p
    have bound := F2 S _ good
    rw [split_card] at bound
    simpa [n,S] using bound

private noncomputable def crt : ZMod 21 ≃+* ZMod 7 × ZMod 3 :=
  ZMod.chineseRemainder (show Nat.Coprime 7 3 by decide)

/-- The actual order-21 roots of unity in each torus coordinate, in CRT labels. -/
noncomputable def embed21 : Grid →+ Plane where
  toFun p := (ZMod.toAddCircle (crt.symm (p.2.1,p.1.1)),
              ZMod.toAddCircle (crt.symm (p.2.2,p.1.2)))
  map_zero' := by
    change (ZMod.toAddCircle (crt.symm 0),ZMod.toAddCircle (crt.symm 0))=0
    simp
  map_add' x y := by
    have a : (x.2.1+y.2.1,x.1.1+y.1.1)=(x.2.1,x.1.1)+(y.2.1,y.1.1) := rfl
    have b : (x.2.2+y.2.2,x.1.2+y.1.2)=(x.2.2,x.1.2)+(y.2.2,y.1.2) := rfl
    simp only [Prod.fst_add,Prod.snd_add,a,b,map_add]; rfl

theorem embed21_injective : Function.Injective embed21 := by
  intro x y eq
  have a := crt.symm.injective (ZMod.toAddCircle_injective 21 (congrArg Prod.fst eq))
  have b := crt.symm.injective (ZMod.toAddCircle_injective 21 (congrArg Prod.snd eq))
  exact Prod.ext (Prod.ext (congrArg (fun p : ZMod 7 × ZMod 3 => p.2) a)
      (congrArg (fun p : ZMod 7 × ZMod 3 => p.2) b))
    (Prod.ext (congrArg (fun p : ZMod 7 × ZMod 3 => p.1) a)
      (congrArg (fun p : ZMod 7 × ZMod 3 => p.1) b))

/-- Completed-Haar-measurable planar sets. The height need not be measurable or bounded. -/
theorem planar_area_le_163_over_441
    (F1 : ∀ (D : Finset Seven) (g : Seven → ℝ), StrictHeight (D : Set Seven) g → D.card ≤ 19)
    (F2 : ∀ (D : Finset (ZMod 3 × Seven)) (g : (ZMod 3 × Seven) → ℝ),
      StrictHeight (D : Set (ZMod 3 × Seven)) g → D.card ≤ 55)
    {S : Set Plane} (meas : NullMeasurableSet S volume)
    {h : Plane → ℝ} (ok : StrictHeight S h) : volume.real S ≤ 163 / 441 := by
  obtain ⟨T,sub,hm,ae⟩ := meas.exists_measurable_subset_ae_eq
  have good : StrictHeight T h :=
    fun x hx y hy z hz mid ne => ok x (sub hx) y (sub hy) z (sub hz) mid ne
  have bound := finite_height_transfer embed21 embed21_injective (grid_capacity F1 F2) hm good
  have card : Fintype.card Grid = 441 := by simp [Grid,Tag,Seven,Fintype.card_prod,ZMod.card]
  rw [card] at bound
  have re := ENNReal.toReal_mono (by finiteness) bound
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at re
  change (441 : ℝ)*volume.real T ≤ 163 at re
  have ans : volume.real T ≤ 163/441 := by linarith
  simpa only [measureReal_def, measure_congr ae] using ans

#print axioms grid_capacity
#print axioms planar_area_le_163_over_441
end PlanarLayerDeficit

