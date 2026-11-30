import QuarterShiftFixedHeight
import RidgeTile

/-! The existing normalized perspective height forbids a single odd extension
even for weak (zero allowed) modular Jensen. -/
namespace QuarterWeakRidge
open RefinedRowGeometry (Pt unitOpen ModRow lift a)
open RefinedTileHeight (energy)
open QuarterShiftFixedHeight (Odd middle ordinary)
open QuarterShiftOddObstruction (partner four_rows)
open RidgeParameters (Data)
noncomputable section

theorem scale_forces_two {k : ℕ} {C t : ℝ} (hC : 0<C) (ht : 0<t) (small : t≤1)
    (sc : (5/2:ℝ) ≤ ((C-1/2)/C)*(1+t)^k) : 2≤k := by
  have frac : (C-1/2)/C < 1 := (div_lt_one hC).2 (by linarith)
  by_contra! bad
  interval_cases k
  · norm_num at sc
    linarith
  · simp only [pow_one] at sc
    have h := mul_lt_mul_of_pos_right frac (by linarith : 0<1+t)
    linarith

/-- One quarter increase of the abscissa at fixed level increases rank by a
factor at least 4/3 whenever C≤1 and the original abscissa is nonnegative. -/
theorem rank_separation {k : ℕ} {C n a₀ a₁ : ℝ} (hk : 2≤k) (n0 : 0≤n)
    (a0 : 0≤a₀) (step : a₁=a₀+1/4) (pole : a₁<C) (C1 : C≤1) :
    4*CriticalCutRank.rank k C n a₀ ≤ 3*CriticalCutRank.rank k C n a₁ := by
  have d0 : 0<C-a₀ := by linarith
  have d1 : 0<C-a₁ := by linarith
  have ratio : n/(C-a₀) ≤ n/(C-a₁) :=
    div_le_div_of_nonneg_left n0 d1 (by linarith)
  obtain ⟨r,hr⟩ : ∃ r : ℕ, k=r+2 := ⟨k-2,by omega⟩
  have id (z : ℝ) (dz : 0<C-z) : CriticalCutRank.rank k C n z*(C-z)
      = n^2*(n/(C-z))^r := by
    rw [hr]
    unfold CriticalCutRank.rank
    rw [pow_add]
    field_simp
  have pair : CriticalCutRank.rank k C n a₀*(C-a₀) ≤
      CriticalCutRank.rank k C n a₁*(C-a₁) := by
    rw [id a₀ d0,id a₁ d1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg n0 d0.le) ratio r)
      (sq_nonneg n)
  have r0 : 0≤CriticalCutRank.rank k C n a₁ := by unfold CriticalCutRank.rank; positivity
  have d : 4*(C-a₁) ≤ 3*(C-a₀) := by linarith
  apply (mul_le_mul_iff_left₀ d0).mp
  nlinarith only [pair,mul_le_mul_of_nonneg_left d r0]

def G (f : Data) (k : ℕ) (A : ℝ) (p : Pt) : ℝ :=
  A+(2*(A+5)/((f.C-1/2)*(f.e/f.C)^k))*CriticalCutRank.rank k f.C (f.n p) (a p)+energy p

def wide (f : Data) (w : Pt) : Prop := unitOpen w ∧ f.e<f.n w ∧ 1/2<a w

theorem moved_strip {f : Data} {w : Pt} (h : wide f w) {t : ℝ}
    (t0 : 1/4≤t) (t1 : t≤1/2) :
    f.strip (w.1+t,w.2-t) := by
  rcases h with ⟨⟨x,X,y,Y⟩,hn,ha⟩
  have hL := f.Llo
  have hU := f.Lhi
  have hp := f.epos
  dsimp [Data.strip,Data.a,a,Data.n,Data.h,Data.H,Data.V,unitOpen] at *
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,Or.inl ?_⟩ <;> linarith

theorem opposite_order {f : Data} {w : Pt} (hw : wide f w) {k : ℕ} (hk : 2≤k)
    {A : ℝ} (a0 : 0≤A) : G f k A (partner w) < G f k A (middle w) := by
  have hp : f.strip (partner w) := moved_strip hw (by norm_num) (by norm_num)
  have hm : f.strip (middle w) := moved_strip hw (by norm_num) (by norm_num)
  let p:=partner w
  let m:=middle w
  have ep := f.epos
  have C0 : 1/2<f.C := by dsimp [Data.C]; linarith only [f.Llo,f.ehi]
  have Cp : 0<f.C := by linarith
  have C1 : f.C≤1 := by dsimp [Data.C]; linarith only [f.Lhi,ep]
  have ap : 0≤a p := by unfold a; linarith only [hp.1.2.1]
  have am : 0≤a m := by unfold a; linarith only [hm.1.2.1]
  have na : f.n p=f.n m := by dsimp [p,m,partner,middle,Data.n]; ring
  have step : a m=a p+1/4 := by dsimp [a,p,m,partner,middle]; ring
  have n0 : 0≤f.n m := ep.le.trans hm.2.1.le
  have n1 : f.n m≤1 := by
    have nh:=hm.2.2.1
    dsimp [Data.H,Data.h,Data.V] at nh
    linarith only [nh,f.Lhi]
  have floorpos : 0<(f.C-1/2)*(f.e/f.C)^k := mul_pos (sub_pos.mpr C0) (pow_pos (div_pos ep Cp) _)
  let lo := (f.C-1/2)*(f.e/f.C)^k
  let M := 2*(A+5)/lo
  have M0 : 0≤M := div_nonneg (by linarith) floorpos.le
  have pay : M*lo=2*(A+5) := div_mul_cancel₀ _ floorpos.ne'
  have floor := (InteriorPoleRank.box_bounds k C0 Cp ep.le hm.2.1.le n1 am hm.2.2.2.1.le).1
  have step_gap := rank_separation hk n0 ap step (hm.2.2.2.1.trans C0) C1
  have floor' : M*lo≤M*CriticalCutRank.rank k f.C (f.n m) (a m) := mul_le_mul_of_nonneg_left floor M0
  have step' := mul_le_mul_of_nonneg_left step_gap M0
  have e0 : 0≤energy m := by unfold energy; positivity
  have e1 : energy p≤1 := by
    obtain ⟨x,X,y,Y⟩:=hp.1
    change 0<p.1 at x; change p.1<1 at X; change 0<p.2 at y; change p.2<1 at Y
    unfold energy
    nlinarith only [mul_nonneg (by linarith : 0≤1-p.1) (by linarith : 0≤1+p.1),
      mul_nonneg (by linarith : 0≤1-p.2) (by linarith : 0≤1+p.2)]
  change A+M*CriticalCutRank.rank k f.C (f.n p) (a p)+energy p <
    A+M*CriticalCutRank.rank k f.C (f.n m) (a m)+energy m
  rw [na]
  nlinarith only [step',floor',pay,e1,e0,a0]

theorem no_single_weak_extension {f : Data} {w : Pt} (hw : wide f w) {k : ℕ}
    (hk : 2≤k) {A : ℝ} (a0 : 0≤A) {S : Pt→Prop} {H : Pt→ℝ}
    (weak : ∀ x y z, S x → S y → S z → ModRow x y z → 2*H y ≤ H x+H z)
    (original : ∀ u, f.strip u → ∀ i j, Odd i j →
      S (lift u i j) ∧ H (lift u i j)=G f k A u)
    {i j : ℤ} (odd : Odd i j) : ¬ S (lift w i j) := by
  intro admitted
  have sp : f.strip (partner w) := moved_strip hw (by norm_num) (by norm_num)
  have sm : f.strip (middle w) := moved_strip hw (by norm_num) (by norm_num)
  have p0 := original (partner w) sp 1 0 (Or.inl ⟨rfl,rfl⟩)
  have p1 := original (partner w) sp 0 1 (Or.inr ⟨rfl,rfl⟩)
  have mid := original (middle w) sm i j odd
  have chosen := original (partner w) sp i j odd
  have r : ModRow (lift (partner w) 1 0) (lift w i j) (lift (partner w) 0 1) := by
    rcases odd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (four_rows w).2.2.1
    · exact (four_rows w).2.2.2
  have u := weak _ _ _ p0.1 admitted p1.1 r
  have z := weak _ _ _ chosen.1 mid.1 admitted (ordinary w i j)
  rw [p0.2,p1.2] at u
  rw [chosen.2,mid.2] at z
  linarith only [u,z,opposite_order hw hk a0]

#print axioms scale_forces_two
#print axioms rank_separation
#print axioms moved_strip
#print axioms opposite_order
#print axioms no_single_weak_extension
end
end QuarterWeakRidge
