import IntegerHeightSlice

/-! An explicit base-M torus slope for the deterministic integer transfer.
The first k coordinates have denominators M through M^k, and the second
coordinates of the same k pairs have denominators M^(k+1) through M^(2k). -/
namespace RadixHeightSlope

open IntegerHeightSlice RefinedRowGeometry
noncomputable section

def component (M r : ℕ) : UnitAddCircle := ((1/(M:ℝ)^r : ℝ) : UnitAddCircle)
def slope (M k : ℕ) : Torus k := fun i => (component M (i.val+1),component M (k+i.val+1))
def width (M : ℕ) : ℝ := 1/(2*(M:ℝ)^2)

private theorem multiple (M r t : ℕ) :
    t • component M r = (((t:ℝ)/(M:ℝ)^r : ℝ) : UnitAddCircle) := by
  unfold component
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring

/-- Multiplication by M steps one denominator back in the radix chain. -/
private theorem step (M t r : ℕ) (pos : 0<M) :
    M • ((((t:ℝ)/(M:ℝ)^(r+1) : ℝ)) : UnitAddCircle) =
      (((t:ℝ)/(M:ℝ)^r : ℝ) : UnitAddCircle) := by
  have h : (M:ℝ)≠0 := by exact_mod_cast pos.ne'
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul]
  congr 1
  rw [pow_succ]
  field_simp

/-- A real lift shorter than one mesh spacing cannot project to a nonzero
point killed by M. This is the only separation estimate used. -/
private theorem mesh_zero (M : ℕ) (pos : 0<M) {x : ℝ} (short : x^2 < 1/(M:ℝ)^2)
    (torsion : M • (x : UnitAddCircle) = 0) : x=0 := by
  have hr : (0:ℝ)<M := by exact_mod_cast pos
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul] at torsion
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp torsion
  rw [zsmul_eq_mul,mul_one] at hz
  have scaled := (lt_div_iff₀ (sq_pos_of_pos hr)).mp short
  have sq : (z:ℝ)^2<1 := by rw [hz]; nlinarith only [scaled]
  have zi : z^2<(1:ℤ) := by exact_mod_cast sq
  have zz : z=0 := by
    by_contra hn
    have hpos : 0<z^2 := sq_pos_of_ne_zero hn
    omega
  rw [zz] at hz
  norm_num at hz
  exact hz.resolve_left pos.ne'

theorem radix_avoids (k M N : ℕ) (pos : 0<M) (room : N<M^(2*k)) :
    avoids N (width M) (slope M k) := by
  intro t tlo thi member
  obtain ⟨v,small,proj⟩ := member
  change normSq v < 2*width M at small
  have hm : (0:ℝ)<M := by exact_mod_cast pos
  have exact_width : 2*width M=1/(M:ℝ)^2 := by unfold width; ring
  rw [exact_width] at small
  have near (i : Fin k) :
      (v i).1^2 < 1/(M:ℝ)^2 ∧ (v i).2^2 < 1/(M:ℝ)^2 := by
    have part := Finset.single_le_sum (f:=fun j : Fin k => (v j).1^2+(v j).2^2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
    change (v i).1^2+(v i).2^2 ≤ normSq v at part
    constructor <;> nlinarith only [part,small,sq_nonneg (v i).1,sq_nonneg (v i).2]
  have integral (r : ℕ) (bound : r≤2*k) :
      (((t:ℝ)/(M:ℝ)^r : ℝ) : UnitAddCircle)=0 := by
    induction r with
    | zero =>
      apply (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
      exact ⟨(t:ℤ),by simp [zsmul_eq_mul]⟩
    | succ r ih =>
      have prev := ih (by omega)
      have kill := (step M t r pos).trans prev
      have coordinate : ∃ x : ℝ, x^2 < 1/(M:ℝ)^2 ∧
          (x:UnitAddCircle)=(((t:ℝ)/(M:ℝ)^(r+1) : ℝ) : UnitAddCircle) := by
        by_cases below : r<k
        · let i : Fin k := ⟨r,below⟩
          have eq := congrArg Prod.fst (congrFun proj i)
          change ((v i).1 : UnitAddCircle) = t • component M (r+1) at eq
          exact ⟨(v i).1,(near i).1,eq.trans (multiple M (r+1) t)⟩
        · let j : Fin k := ⟨r-k,by omega⟩
          have eq := congrArg Prod.snd (congrFun proj j)
          change ((v j).2 : UnitAddCircle) = t • component M (k+(r-k)+1) at eq
          rw [show k+(r-k)+1=r+1 by omega] at eq
          exact ⟨(v j).2,(near j).2,eq.trans (multiple M (r+1) t)⟩
      obtain ⟨x,hx,repr⟩ := coordinate
      have xzero := mesh_zero M pos hx (repr ▸ kill)
      rw [←repr,xzero,AddCircle.coe_zero]
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (integral (2*k) le_rfl)
  rw [zsmul_eq_mul,mul_one] at hz
  have powpos : 0<(M:ℝ)^(2*k) := pow_pos hm _
  have tpos : 0<(t:ℝ) := by exact_mod_cast (by omega : 0<t)
  have top : (t:ℝ)<(M:ℝ)^(2*k) := by exact_mod_cast thi.trans_lt room
  have ulo : (0:ℝ)<z := by rw [hz]; exact div_pos tpos powpos
  have uhi : (z:ℝ)<1 := by rw [hz]; exact (div_lt_one powpos).mpr top
  have il : (0:ℤ)<z := by exact_mod_cast ulo
  have ih : z<(1:ℤ) := by exact_mod_cast uhi
  omega

/-- For all offsets, the concrete radix slope gives a progression-free
integer pullback from a common height slice of the seven-polygon tile. -/
theorem seven_polygon_radix_transfer :
    ∃ h : Pt → ℝ, Measurable h ∧ ∀ (k M N : ℕ), 0<M → N<M^(2*k) →
      ∀ (lower : ℝ) (offset : Torus k),
      ThreeAPFree ((hits N SevenTileHeight.tile h lower (width M) offset
        (slope M k) : Finset ℕ) : Set ℕ) ∧
      (hits N SevenTileHeight.tile h lower (width M) offset (slope M k)).card ≤ rothNumberNat N := by
  obtain ⟨h,meas,transfer⟩ := seven_polygon_integer_transfer
  exact ⟨h,meas,fun k M N pos room lower off =>
    transfer k N lower (width M) off (slope M k) (radix_avoids k M N pos room)⟩

#print axioms radix_avoids
#print axioms seven_polygon_radix_transfer
end
end RadixHeightSlope
