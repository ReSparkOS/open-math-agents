import RidgePoleTradeHeight
import RidgeConvexBarrierGeometry

namespace RidgeGridCeiling
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open HorizonRidgeParameters
noncomputable section
local notation "L" => (11/19:ℝ)
local notation "δ" => (149981/1900000:ℝ)
local notation "H" => (7/19:ℝ)
local notation "h" => (9/38:ℝ)
local notation "S" => (L-1/2-δ)
def up (t : ℝ) (p : Pt) : Pt := (p.1,p.2+t)
def baseN (w : Pt) : ℝ := w.1+w.2-(2-L)
def roof (a : ℝ) := min (L-a/2) (min H (max h (h+a/2-S)))
def old (p : Pt) := unitOpen p ∧ p.1+p.2<(3-L)/2 ∧
  ((1/2<p.1 ∧ L<p.1+p.2 ∧ p.1+p.2<L+1/2 ∧ δ<p.1-1/2+(p.1+p.2-L)) ∨
   (1/2<p.1 ∧ p.2<1/2 ∧ L+1/2<p.1+p.2) ∨
   (p.1<1/2 ∧ 1/2<p.2 ∧ L+1/2<p.1+p.2 ∧ 3/2<2*p.1+p.2))
def newBase (w : Pt) := unitOpen w ∧ 0<baseN w ∧ baseN w<H ∧ 1-w.1<1/2 ∧
  (baseN w<h ∨ baseN w-h+S<1-w.1)
def gate (w : Pt) := roof (1-w.1)*(L-(1-w.1))<baseN w*(L-(1-w.1)/2)
def limitTile (p : Pt) := old p ∨ ∃ w i j, newBase w ∧
  ((i=(1:ℤ) ∧ j=(0:ℤ)) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=0 ∧ gate w)) ∧ p=lift w i j

def onGrid (q : ℕ) (p : Pt) := ∃ k l : ℤ, (q:ℝ)*p.1=k ∧ (q:ℝ)*p.2=l

/-- An integer-affine grid slack with rational constant has a uniform gap. -/
theorem gap {q : ℕ} (hq : 0<q) {p : Pt} (grid : onGrid q p)
    (i j b : ℤ) (pos : 0<(i:ℝ)*p.1+(j:ℝ)*p.2+(b:ℝ)/1900000) :
    1 ≤ (1900000*(q:ℝ))*((i:ℝ)*p.1+(j:ℝ)*p.2+(b:ℝ)/1900000) := by
  obtain ⟨k,l,hk,hl⟩ := grid
  let z : ℤ := 1900000*(i*k+j*l)+b*q
  have ident : (1900000*(q:ℝ))*((i:ℝ)*p.1+(j:ℝ)*p.2+(b:ℝ)/1900000)=(z:ℝ) := by
    dsimp [z]; push_cast; rw [←hk,←hl]; ring
  have zp : 0<(z:ℝ) := ident ▸ mul_pos (by positivity) pos
  have zz : (0:ℤ)<z := by exact_mod_cast zp
  rw [ident]; exact_mod_cast (show (1:ℤ)≤z by omega)

def trim (q : ℕ) := 1/(100000000*(q:ℝ))
theorem small {q : ℕ} (hq : 0<q) : 0<trim q ∧ trim q≤1/100000000 := by
  have one : (1:ℝ)≤q := by exact_mod_cast hq
  dsimp [trim]; constructor
  · positivity
  · apply one_div_le_one_div_of_le (by norm_num); linarith

theorem slack {q : ℕ} (hq : 0<q) {p : Pt} (grid : onGrid q p)
    (i j b : ℤ) (pos : 0<(i:ℝ)*p.1+(j:ℝ)*p.2+(b:ℝ)/1900000) :
    12*trim q < (i:ℝ)*p.1+(j:ℝ)*p.2+(b:ℝ)/1900000 := by
  have g := gap hq grid i j b pos
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  dsimp [trim]; rw [mul_one_div]
  apply (div_lt_iff₀ (by positivity)).2
  linarith only [g]

private theorem old_shift {q : ℕ} (hq : 0<q) {p : Pt} (grid : onGrid q p) (hp : old p) :
    (RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2).P (up (4*trim q) p) := by
  obtain ⟨⟨px,pX,py,pY⟩,pc,hp⟩ := hp
  have ep := (small hq).1
  have yy := slack hq grid 0 (-1) 1900000 (by push_cast; linarith only [pY])
  have cc := slack hq grid (-1) (-1) 2300000 (by push_cast; linarith only [pc])
  dsimp [Data.P,RidgeConvexBarrier.frame,up,RefinedRowGeometry.unitOpen]
  refine ⟨⟨px,pX,by linarith,by linarith⟩,by linarith,?_⟩
  rcases hp with a|a|a
  · obtain ⟨x,l,u,z⟩ := a
    have uu := slack hq grid (-1) (-1) 2050000 (by push_cast; linarith only [u])
    left; refine ⟨x,?_,?_,?_⟩ <;> linarith
  · obtain ⟨x,y,l⟩ := a
    have yu := slack hq grid 0 (-1) 950000 (by push_cast; linarith only [y])
    right; left; refine ⟨x,?_,?_⟩ <;> linarith
  · obtain ⟨x,y,l,z⟩ := a
    right; right; refine ⟨x,?_,?_,?_⟩ <;> linarith

private theorem strip_shift {q : ℕ} (hq : 0<q) {w : Pt} (grid : onGrid q w) (hw : newBase w) :
    (RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2).strip (up (8*trim q) w) := by
  obtain ⟨⟨wx,wX,wy,wY⟩,nl,nu,a,side⟩ := hw
  dsimp [baseN] at nl nu side
  have ep := (small hq).1
  have yy := slack hq grid 0 (-1) 1900000 (by push_cast; linarith only [wY])
  have nn := slack hq grid (-1) (-1) 3400000 (by push_cast; linarith only [nu])
  dsimp [Data.strip,Data.start,Data.T,Data.n,Data.h,Data.H,Data.V,Data.a,RefinedRowGeometry.a,
    RidgeConvexBarrier.frame,up,RefinedRowGeometry.unitOpen]
  refine ⟨⟨wx,wX,by linarith,by linarith⟩,by linarith,by linarith,a,?_⟩
  rcases side with lo|hi
  · have l := slack hq grid (-1) (-1) 3150000 (by push_cast; linarith only [lo])
    left; linarith
  · have r := slack hq grid (-2) (-1) 5049981 (by push_cast; linarith only [hi])
    right; linarith

private theorem gate_shift {q : ℕ} (hq : 0<q) {w : Pt} (hw : newBase w) (ok : gate w) :
    RidgePoleTrade.patch (RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2)
      (trim q) (up (8*trim q) w) := by
  let f := RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2
  let a := 1-w.1
  let n := baseN w
  let e := trim q
  have ep : 0<e := (small hq).1
  have es : e≤1/100000000 := (small hq).2
  have al : 0≤a := by dsimp [a]; linarith only [hw.1.2.1]
  have ah : a<1/2 := hw.2.2.2.1
  have nl : 0<n := hw.2.1
  have nh : n<H := hw.2.2.1
  have rho : f.roof (a/2)≤roof a := by
    unfold Data.roof roof Data.shoulder
    apply min_le_min le_rfl
    apply min_le_min (by norm_num [f,RidgeConvexBarrier.frame,Data.H,Data.h,Data.V])
    apply max_le_max (by norm_num [f,RidgeConvexBarrier.frame,Data.h])
    dsimp [f,RidgeConvexBarrier.frame,Data.h,Data.start,Data.T,e] at *
    linarith only [ep]
  have orig : roof a*(L-a)<n*(L-a/2) := ok
  have bound := (mul_le_mul_of_nonneg_right rho (by linarith only [ah] : 0≤L-a)).trans_lt orig
  have raised := mul_lt_mul_of_pos_left bound (show 0<1+e+e by linarith only [ep])
  have cost : 0<8*(L-a/2-e)-n-2*n*(L-a/2) := by
    have u := mul_nonneg nl.le al
    nlinarith only [u,es,nh,ah]
  change (1+e+e)*f.roof (a/2)*(L-e+e-a) <
    (w.1+(w.2+8*e)-(2-L))*(L-e-a/2)
  have lev : w.1+(w.2+8*e)-(2-L)=n+8*e := by dsimp [n,baseN]; ring
  rw [lev]
  nlinarith only [raised,mul_pos ep cost]

theorem translated_inclusion {q : ℕ} (hq : 0<q) {p : Pt} (hg : onGrid q p) (hp : limitTile p) :
    let f := RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2
    f.tile (RidgePoleTrade.patch f (trim q)) (up (4*trim q) p) := by
  rcases hp with oldp|⟨w,i,j,hw,tag,rfl⟩
  · exact Or.inl (old_shift hq hg oldp)
  obtain ⟨x,y,hx,hy⟩ := hg
  dsimp [lift] at hx hy
  have wg : onGrid q w := by
    refine ⟨2*x-q*i,2*y-q*j,?_,?_⟩ <;> push_cast <;> first | linarith only [hx] | linarith only [hy]
  refine Or.inr ⟨up (8*trim q) w,i,j,⟨strip_shift hq wg hw,?_⟩,?_⟩
  · rcases tag with o|o|⟨u,v,gatew⟩
    · exact Or.inl o
    · exact Or.inr (Or.inl o)
    · exact Or.inr (Or.inr ⟨u,v,gate_shift hq hw gatew⟩)
  · apply Prod.ext <;> dsimp [up,lift] <;> ring

def multiplier (q : ℕ) := 100000000*q
def gridCap (q : ℕ) (hq : 0<q) :=
  RidgePoleTrade.cap (RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2)
    (trim q) (multiplier q*5)

theorem grid_height (q : ℕ) (hq : 0<q) : ∃ V : Pt → ℝ,
    (∀ p, onGrid q p → limitTile p → 0≤V p ∧ V p≤gridCap q hq) ∧
    (∀ x y z, onGrid q x → onGrid q y → onGrid q z →
      limitTile x → limitTile y → limitTile z → ModRow x y z →
      RefinedTileHeight.chord x z≤V x+V z-2*V y) := by
  let e := trim q
  let f := RidgeConvexBarrier.frame e (small hq).1 (small hq).2
  have enough : 1≤(multiplier q:ℝ)*(f.e+e) := by
    change 1≤((100000000*q:ℕ):ℝ)*(trim q+trim q)
    dsimp [trim]; push_cast; field_simp; linarith
  obtain ⟨_,W,_,bd,gain⟩ := RidgePoleTrade.admissible f (small hq).1.le
    (by have := (small hq).2; dsimp [e]; linarith : e≤1/16) (multiplier q) enough
  refine ⟨fun p => W (up (4*e) p),fun p gp hp => bd _ (translated_inclusion hq gp hp),?_⟩
  intro x y z gx gy gz tx ty tz row
  obtain ⟨k,l,rx,ry⟩ := row
  have r : ModRow (up (4*e) x) (up (4*e) y) (up (4*e) z) :=
    ⟨k,l,rx,by dsimp [up]; linarith only [ry]⟩
  have paid := gain _ _ _ (translated_inclusion hq gx tx) (translated_inclusion hq gy ty)
    (translated_inclusion hq gz tz) r
  dsimp only [RefinedTileHeight.chord,up] at paid ⊢
  linarith only [paid]

#print axioms translated_inclusion
#print axioms grid_height


theorem gridCap_le (q : ℕ) (hq : 0<q) :
    gridCap q hq ≤ (2:ℝ)^(12*multiplier q+16) := by
  let k := multiplier q
  have kp : 0<k := by dsimp [k,multiplier]; positivity
  have one : (1:ℝ)≤k := by exact_mod_cast kp
  have e : trim q=1/(k:ℝ) := by simp [k,multiplier,trim]
  have id : gridCap q hq =
      192*(k:ℝ)^2+8+(192*(k:ℝ)^2+12)*(k:ℝ)^2*(1+128*3^(k*5)) := by
    dsimp only [gridCap,RidgePoleTrade.cap,RidgePoleTrade.offset,RidgePoleTrade.factor,
      RidgePoleTrade.ceiling,RidgeConvexBarrier.frame,ParametricSlantOld.M]
    change _ = _
    simp only [← show k=multiplier q from rfl]
    rw [e,sub_self,max_self]
    field_simp
    ring
  have bin : (3:ℝ)^(k*5)≤2^(8*k) := by
    rw [Nat.mul_comm k 5,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have sk : (k:ℝ)^2≤(k:ℝ)^4 := pow_le_pow_right₀ one (by decide)
  have k2 : (1:ℝ)≤(k:ℝ)^2 := one_le_pow₀ one
  have k4 : (1:ℝ)≤(k:ℝ)^4 := one_le_pow₀ one
  have bpos : (1:ℝ)≤2^(8*k) := one_le_pow₀ (by norm_num)
  have a : 192*(k:ℝ)^2+8 ≤ 200*(k:ℝ)^4 := by linarith
  have f1 : (192*(k:ℝ)^2+12)*(k:ℝ)^2 ≤ 204*(k:ℝ)^4 := by nlinarith only [sk]
  have f2 : (1:ℝ)+128*3^(k*5)≤129*2^(8*k) := by linarith
  have prod := mul_le_mul f1 f2 (by positivity) (by positivity)
  have a' := mul_le_mul_of_nonneg_left bpos (show 0≤200*(k:ℝ)^4 by positivity)
  have nk : ∀ j : ℕ, j≤2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      have : 0<(2:ℕ)^j := by positivity
      omega
  have small : (k:ℝ)^4≤2^(4*k) := by
    rw [Nat.mul_comm 4 k,pow_mul]
    have cast : (k:ℝ)≤2^k := by exact_mod_cast nk k
    exact pow_le_pow_left₀ (by positivity) cast _
  rw [id]
  change _≤(2:ℝ)^(12*k+16)
  calc
    _ ≤ 65536*(k:ℝ)^4*2^(8*k) := by
      have z : 0≤(k:ℝ)^4*(2:ℝ)^(8*k) := by positivity
      nlinarith only [a,prod,a',z]
    _ ≤ 65536*(2:ℝ)^(4*k)*2^(8*k) := by gcongr
    _ = _ := by
      rw [show (65536:ℝ)=2^16 by norm_num,←pow_add,←pow_add]
      congr 1 <;> omega

#print axioms gridCap_le
end
end RidgeGridCeiling
