import JointCornerFrame
import JointCornerMass

/-! Uniform partner geometry for arbitrary measurable subsets of the three top sheets. -/
namespace JointCornerSupportPrice
open RefinedRowGeometry (Pt lift ModRow)
open JointCornerBase (params)
open JointCornerFrame (A D X η cap Triangle level)
noncomputable section

def notch : ℝ := 11328900000003869/7738000000000000
def s (w : Pt) := w.1-A
def r (w : Pt) := s w+level w
def partner (p w : Pt) : Pt := (w.1-p.1,w.2-p.2)

theorem reflection_row (p w : Pt) (i j : ℤ) : ModRow p (lift w i j) (partner p w) := by
  refine ⟨-i,-j,?_,?_⟩ <;> dsimp [lift,partner] <;> push_cast <;> ring

private theorem in_first {q : Pt} (xl : 1/2<q.1) (xr : q.1<193/351)
    (lo : 104848/93015<2*q.1+q.2) (hi : q.1+q.2<571/530) :
    q∈JointCornerMass.oldWitness := by
  apply Or.inl
  apply RationalTrapezoidMass.mem_window_iff.mpr
  refine ⟨⟨1/2,193/351,-2,104848/93015,-1,571/530⟩,by simp [JointCornerBase.cells],?_⟩
  norm_num [RationalTrapezoidMass.Cell.contains]
  exact ⟨⟨xl,xr⟩,by linarith only [lo],by linarith only [hi]⟩

private theorem zero_sum {w : Pt} (hs : params.strip w) (sc : params.scorePatch w) :
    73/100<(lift w 0 0).1+(lift w 0 0).2 := by
  let a := RefinedRowGeometry.a w
  have half : a<1/2 := hs.2.2.2.1
  have roof : (1/5:ℝ)≤params.roof (a/2) := by
    simp only [JointRidgeParameters.Data.roof,le_min_iff]
    refine ⟨?_,?_,le_trans ?_ (le_max_left _ _)⟩
    · dsimp [params]; linarith only [half]
    · norm_num [JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,params]
    · norm_num [JointRidgeParameters.Data.h,params]
  have pos : 0<params.C-a := by dsimp [JointRidgeParameters.Data.C,params]; linarith only [half]
  have den : 0<params.C-a/2 := by dsimp [JointRidgeParameters.Data.C,params]; linarith only [half]
  have ratio : (23/100)*(params.C-a/2)≤params.C-a := by
    dsimp [JointRidgeParameters.Data.C,params]; linarith only [half]
  have lo := mul_le_mul_of_nonneg_right roof pos.le
  have prodpos : 0≤params.roof (a/2)*(params.C-a) := by linarith only [lo,pos]
  have trim := mul_le_mul_of_nonneg_right (show (1:ℝ)≤1+params.e by norm_num [params]) prodpos
  change (1+params.e)*params.roof (a/2)*(params.C-a)<params.n w*(params.C-a/2) at sc
  rw [mul_assoc] at sc
  have comparing : (23/500)*(params.C-a/2)<params.n w*(params.C-a/2) := by linarith only [ratio,lo,trim,sc]
  have levelLo : 23/500<params.n w := by
    by_contra! u
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right u den.le)) comparing
  dsimp [JointRidgeParameters.Data.n,params] at levelLo
  dsimp [lift]; push_cast; linarith only [levelLo]

theorem zero_partner {u w : Pt} (hs : params.strip u) (sc : params.scorePatch u)
    (top : Triangle w) (cost : (lift u 0 0).1-X<s w) :
    partner (lift u 0 0) w ∈ JointCornerMass.oldWitness ∧
    12/25<(partner (lift u 0 0) w).2 := by
  let p := lift u 0 0
  have sumLo : 73/100<p.1+p.2 := zero_sum hs sc
  have lo : 1/4<p.1 := by
    have t : 1-u.1<1/2 := hs.2.2.2.1
    dsimp [p,lift]; push_cast; linarith only [t]
  have hi : p.2<1/2 := by
    have t := hs.1.2.2.2
    dsimp [p,lift]; push_cast; linarith only [t]
  change p.1-X<s w at cost
  obtain ⟨_,wx,wy,wv,wr⟩ := top
  change partner p w ∈ _ ∧ _ < (partner p w).2
  dsimp [X,A,D,η,cap,s,level] at cost wx wy wv wr
  constructor
  · apply in_first
    all_goals dsimp [partner]; linarith only [lo,hi,sumLo,cost,wx,wy,wv,wr]
  · dsimp [partner]; linarith only [hi,wx,wv]

theorem notch_partner {u w : Pt} (hs : params.strip u) (top : Triangle w)
    (cut : 2*(lift u 0 1).1+(lift u 0 1).2<notch)
    (cost : cap+2*(lift u 0 1).1+(lift u 0 1).2-notch<r w) :
    partner (lift u 0 1) w ∈ JointCornerMass.oldWitness ∧
    (partner (lift u 0 1) w).2<1/20 := by
  let p := lift u 0 1
  have lo : 1/4<p.1 := by
    have t : 1-u.1<1/2 := hs.2.2.2.1
    dsimp [p,lift]; push_cast; linarith only [t]
  have ps : (321/265:ℝ)+1/2000000000000<p.1+p.2 := by
    have t := hs.2.1
    dsimp [JointRidgeParameters.Data.n,params] at t
    dsimp [p,lift]; push_cast; linarith only [t]
  change 2*p.1+p.2<notch at cut
  change cap+2*p.1+p.2-notch<r w at cost
  obtain ⟨_,wx,wy,wv,wr⟩ := top
  change partner p w ∈ _ ∧ (partner p w).2<_
  dsimp [notch,r,s,level,X,A,D,η,cap] at cut cost wx wy wv wr
  constructor
  · apply in_first
    all_goals dsimp [partner]; linarith only [lo,ps,cut,cost,wx,wy,wv,wr]
  · dsimp [partner]; linarith only [ps,cut,wy]

#print axioms zero_partner
#print axioms notch_partner
#print axioms reflection_row
end
end JointCornerSupportPrice
