import Mathlib.Tactic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Convex supports for modular midpoint inequalities. The period group is arbitrary.
The necessity theorem quantifies over every real-valued height on the support. -/
namespace ConvexTorusBarrier

/-- A telescoping Farkas certificate, with the ordinary curvature normalized to c. -/
theorem chain_dual (h : ℕ → ℝ) (n : ℕ) (c : ℝ)
    (steps : ∀ j < n, 2*h (j+1)+c ≤ h j+h (j+2)) :
    h 1-h 0+(n:ℝ)*c ≤ h (n+1)-h n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have before := ih (fun j hj => steps j (by omega))
    have last := steps n (by omega)
    push_cast
    linarith

/-- Local quasiconvexity on the segment with endpoint heights b and B
bounds the two interior heights c and A. The half-shift ties force a contradiction. -/
theorem quasiconvex_dual {a b c A B : ℝ}
    (fold₀ : a ≤ A) (fold₁ : B ≤ b)
    (inside₀ : A ≤ max b B) (inside₁ : c ≤ max b B) (bend : 2*b < a+c) : False := by
  rw [max_eq_left fold₁] at inside₀ inside₁
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Admissible (L : AddSubgroup E) (S : Set E) (h : E → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z-(y+y) ∈ L →
    2*h y + ‖x-z‖^2 ≤ h x + h z

def Packs (L : AddSubgroup E) (S : Set E) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, (b-a)+(b-a) ∈ L → a=b

omit [InnerProductSpace ℝ E] in
private theorem paired {L : AddSubgroup E} {S : Set E} {h : E → ℝ}
    (ok : Admissible L S h) {a b : E} (ha : a∈S) (hb : b∈S)
    (hp : (b-a)+(b-a) ∈ L) : h a=h b := by
  have e₁ : b+b-(a+a) ∈ L := by convert hp using 1; abel
  have e₂ : a+a-(b+b) ∈ L := by convert L.neg_mem hp using 1; abel
  have u := ok b hb a ha b hb e₁
  have v := ok a ha b hb a ha e₂
  simp at u v
  linarith

theorem necessity {L : AddSubgroup E} {S : Set E} {h : E → ℝ}
    (op : IsOpen S) (cv : Convex ℝ S) (ok : Admissible L S h) : Packs L S := by
  intro a ha b hb hp
  by_contra ne
  let w := b-a
  have wn : w ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  let line (s : ℝ) := a+s • w
  let I : Set ℝ := line ⁻¹' S
  have lin : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have l0 : line 0 = a := by simp [line]
  have l1 : line 1 = b := by simp [line,w]
  have h0 : (0 : ℝ)∈I := by change line 0 ∈ S; rwa [l0]
  have h1 : (1 : ℝ)∈I := by change line 1 ∈ S; rwa [l1]
  have convI : Convex ℝ I := by
    have eqline : line = ⇑(AffineMap.lineMap (k:=ℝ) a b) := by
      funext t
      simp [line,w,AffineMap.lineMap_apply,add_comm]
    change Convex ℝ (line ⁻¹' S)
    rw [eqline]
    exact Convex.affine_preimage _ cv
  obtain ⟨ε,ep,incl⟩ := Metric.isOpen_iff.mp (op.preimage lin) 1 h1
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt ep
  let n := k+1
  let t := 1/(n:ℝ)
  have npos : 0 < (n:ℝ) := by dsimp [n]; positivity
  have tn : 0 < t := by dsimp [t]; positivity
  have small : t < ε := by simpa [t,n] using hk
  have nt : (n:ℝ)*t=1 := by dsimp [t]; field_simp
  have end_mem : 1+t ∈ I := incl (by simpa [Real.dist_eq,abs_of_pos tn] using small)
  let p (j : ℕ) := line ((j:ℝ)*t)
  have mem (j : ℕ) (hj : j ≤ n+1) : p j ∈ S := by
    apply convI.ordConnected.out h0 end_mem
    constructor
    · positivity
    · have hj' : (j:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hj
      nlinarith [mul_le_mul_of_nonneg_right hj' tn.le]
  have p0 : p 0 = a := by simp [p,l0]
  have pn : p n = b := by simp [p,nt,l1]
  have shift : p (n+1)-p 1 = w := by
    dsimp only [p,line]
    push_cast
    rw [add_mul,nt,one_mul]
    module
  have fold0 := paired ok ha hb hp
  have fold1 := paired ok (mem 1 (by omega)) (mem (n+1) (by omega)) (by rwa [shift])
  have len : 0 < ‖(2*t) • w‖^2 := by
    have nz : (2*t) • w ≠ 0 := smul_ne_zero (by positivity) wn
    positivity
  have steps (j : ℕ) (hj : j < n) :
      2*h (p (j+1)) + ‖(2*t) • w‖^2 ≤ h (p j)+h (p (j+2)) := by
    have eqn : p j+p (j+2)-(p (j+1)+p (j+1))=0 := by
      dsimp [p,line]
      push_cast
      module
    have diff : p j-p (j+2) = -((2*t) • w) := by
      dsimp [p,line]
      push_cast
      module
    have res := ok _ (mem _ (by omega)) _ (mem (j+1) (by omega)) _ (mem (j+2) (by omega))
      (eqn ▸ L.zero_mem)
    simpa [diff] using res
  have total := chain_dual (fun j => h (p j)) n _ steps
  rw [p0,pn,fold0,fold1] at total
  nlinarith [mul_pos npos len]

theorem sufficiency {L : AddSubgroup E} {S : Set E} (cv : Convex ℝ S)
    (pack : Packs L S) : Admissible L S (fun x => 2*‖x‖^2) := by
  intro x hx y hy z hz congr
  let m := (1/2:ℝ) • (x+z)
  have hm : m∈S := by simpa [m,midpoint_eq_smul_add,invOf_eq_inv,one_div] using cv.midpoint_mem hx hz
  have twice : m+m=x+z := by dsimp [m]; module
  have pm : (m-y)+(m-y)∈L := by
    convert congr using 1
    rw [← twice]
    abel
  have ym := pack y hy m hm pm
  rw [ym]
  dsimp [m]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ)),
    mul_pow,norm_add_sq_real,norm_sub_sq_real]
  ring_nf
  exact le_rfl

theorem exists_height_iff_packs {L : AddSubgroup E} {S : Set E}
    (op : IsOpen S) (cv : Convex ℝ S) :
    (∃ h, Admissible L S h) ↔ Packs L S :=
  ⟨fun ⟨_,h⟩ => necessity op cv h, fun p => ⟨_,sufficiency cv p⟩⟩

open MeasureTheory in
/-- The sharp packing upper bound in covolume form. Applied to the half-period
lattice, F can be taken to be its usual half-open fundamental parallelepiped. -/
theorem measure_le_fundamental_domain [MeasurableSpace E] [BorelSpace E]
    {L : AddSubgroup E} (Λ : AddSubgroup E) [Countable Λ] {μ : Measure E}
    [MeasurableConstVAdd Λ E] [VAddInvariantMeasure Λ E μ] {F S : Set E}
    (fund : IsAddFundamentalDomain Λ F μ) (double : ∀ w ∈ Λ, w+w ∈ L)
    (op : IsOpen S) (cv : Convex ℝ S) (h : E → ℝ) (ok : Admissible L S h) :
    μ S ≤ μ F := by
  by_contra! greater
  obtain ⟨a,ha,b,hb,g,ng,move⟩ :=
    fund.exists_ne_zero_vadd_eq op.measurableSet.nullMeasurableSet greater
  change (g:E)+a=b at move
  have diff : b-a=(g:E) := by rw [← move]; abel
  have ab := necessity op cv ok a ha b hb (by rw [diff]; exact double g g.property)
  apply ng
  apply Subtype.ext
  change (g:E)=0
  rw [← diff,← ab,sub_self]

#print axioms chain_dual
#print axioms quasiconvex_dual
#print axioms exists_height_iff_packs
#print axioms measure_le_fundamental_domain
end ConvexTorusBarrier
