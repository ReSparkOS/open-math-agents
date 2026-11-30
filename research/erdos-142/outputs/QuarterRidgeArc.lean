import QuarterWeakRidge
import QuarterArcSingleton

/-! Physical pointwise exclusion on a fixed retuned diagonal, for arbitrary
heights strictly convex along its retained old arc. -/
namespace QuarterRidgeArc
open RefinedRowGeometry (Pt unitOpen ModRow lift a)
open RidgeParameters (Data)
open QuarterShiftFixedHeight (Odd)
open QuarterWeakRidge (wide)
open Set
noncomputable section

def wrap (t : ℝ) : ℤ := if t<2 then 0 else 1
def chart (f : Data) (n t : ℝ) : Pt :=
  (1/2-t/4+wrap t,(2-f.L+n)/2+t/4-wrap t)
def base (f : Data) (n t : ℝ) : Pt := (1-t/2,1-f.L+n+t/2)

theorem transports (f : Data) (n : ℝ) {x y z : ℝ} (row : QuarterArcSingleton.Row x y z) :
    ModRow (chart f n x) (chart f n y) (chart f n z) := by
  obtain ⟨k,hk⟩:=row
  refine ⟨-k+wrap x+wrap z-2*wrap y,k-wrap x-wrap z+2*wrap y,?_,?_⟩ <;>
    dsimp [chart] <;> push_cast <;> linarith only [hk]

theorem first (f : Data) (n : ℝ) {t : ℝ} (t2 : t<2) :
    chart f n t=lift (base f n t) 0 1 := by
  ext <;> simp [chart,base,lift,wrap,t2] <;> ring

theorem second (f : Data) (n : ℝ) {t : ℝ} (t0 : 0≤t) :
    chart f n (t+2)=lift (base f n t) 1 0 := by
  have h : ¬t+2<2 := by linarith
  ext <;> simp [chart,base,lift,wrap,h] <;> ring

theorem full_old_arc {f : Data} {w : Pt} (hw : wide f w) {t : ℝ}
    (t0 : 0<t) (t1 : t<1) : f.strip (base f (f.n w) t) := by
  have LF:=f.Llo
  have UF:=f.Lhi
  have ep:=f.epos
  obtain ⟨⟨x,X,y,Y⟩,hn,ha⟩:=hw
  dsimp [Data.strip,base,Data.a,a,Data.n,Data.h,Data.H,Data.V,unitOpen] at *
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,Or.inl ?_⟩ <;> linarith

/-- The height can be redesigned throughout both old odd sheets. Strict
convexity on the first whole simple arc of THIS level suffices. There is
no assumption on the value or gradient at the candidate site. -/
theorem no_single {f : Data} {w : Pt} (hw : wide f w)
    {S : Pt→Prop} {H : Pt→ℝ}
    (old : ∀ u, f.strip u → ∀ i j, Odd i j → S (lift u i j))
    (weak : ∀ x y z, S x → S y → S z → ModRow x y z → 2*H y≤H x+H z)
    (conv : StrictConvexOn ℝ (Ioo 0 1) (fun t => H (chart f (f.n w) t)))
    {i j : ℤ} (odd : Odd i j) : ¬ S (lift w i j) := by
  have sold : ∀ t, 0<t → t<1 → S (chart f (f.n w) t) ∧ S (chart f (f.n w) (t+2)) := by
    intro t t0 t1
    have h:=full_old_arc hw t0 t1
    rw [first f (f.n w) (by linarith : t<2),second f (f.n w) t0.le]
    exact ⟨old _ h 0 1 (Or.inr ⟨rfl,rfl⟩),old _ h 1 0 (Or.inl ⟨rfl,rfl⟩)⟩
  have back : base f (f.n w) (2*a w)=w := by
    ext <;> dsimp [base,Data.n,a] <;> ring
  have wa:=hw.2.2
  have apos : 0<2*a w := by linarith
  have ab : 2*a w<2 := by have x:=hw.1.1; dsimp [a] at *; linarith
  have vd : 0<2*a w-1 := by linarith
  have vu : 2*a w-1<1 := by linarith
  have wk := fun x y z hx hy hz r => weak _ _ _ hx hy hz (transports f (f.n w) (x:=x) (y:=y) (z:=z) r)
  rcases odd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no:=QuarterArcSingleton.no_single_gap sold wk conv vd vu
        (e:=2*a w+2) (Or.inr (by ring))
    rwa [second f (f.n w) apos.le,back] at no
  · have no:=QuarterArcSingleton.no_single_gap sold wk conv vd vu
        (e:=2*a w) (Or.inl (by ring))
    rwa [first f (f.n w) ab,back] at no

#print axioms transports
#print axioms full_old_arc
#print axioms no_single
end
end QuarterRidgeArc
