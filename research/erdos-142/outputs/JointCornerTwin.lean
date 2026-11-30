import JointCornerRestoration

/-! A restored point has the same height as an actual tag-10 twin.
A proper row in the same finite old trapezoid also has it as midpoint. -/
namespace JointCornerTwin
open RefinedRowGeometry (Pt lift ModRow)
open RefinedTileHeight (chord)
open JointCornerBase (params)
open JointCornerFrame (X D)
noncomputable section

def Donor (w p : Pt) : Prop :=
    (params.scorePatch w ∧ p=lift w 0 0 ∧ p.1<X+D) ∨
    (p=lift w 0 1 ∧ 2*p.1+p.2<11328900000003869/7738000000000000)

/-- The vanished boundary lines are included when ruling out a strict top-tier lift. -/
def ClosedDonor (w p : Pt) : Prop :=
    (p=lift w 0 0 ∧ p.1≤X+D) ∨
    (p=lift w 0 1 ∧ 2*p.1+p.2≤11328900000003869/7738000000000000)

theorem Donor.closed {w p : Pt} (d : Donor w p) : ClosedDonor w p := by
  rcases d with ⟨_,eq,h⟩ | ⟨eq,h⟩
  · exact Or.inl ⟨eq,h.le⟩
  · exact Or.inr ⟨eq,h.le⟩

def tag10Cell : RationalTrapezoidMass.Cell :=
  ⟨3/4,877/1060,-1,128400000000053/106000000000000,0,1/2⟩

theorem cell_in_old {p : Pt} (inside : tag10Cell.contains p) : p∈JointCornerMass.oldWitness := by
  exact Or.inl (RationalTrapezoidMass.mem_window_iff.mpr
    ⟨tag10Cell,by simp [tag10Cell,JointCornerBase.cells],inside⟩)

theorem twin_interior {w p : Pt} (sw : params.strip w) (del : ClosedDonor w p) :
    tag10Cell.contains (lift w 1 0) := by
  have a : 1-w.1<1/2 := sw.2.2.2.1
  have n := sw.2.1
  have wy := sw.1.2.2.2
  dsimp [JointRidgeParameters.Data.n,params] at n
  rcases del with ⟨rfl,hx⟩|⟨rfl,hx⟩
  all_goals
    norm_num [lift,X,D] at hx
    norm_num [tag10Cell,RationalTrapezoidMass.Cell.contains,lift]
    exact ⟨⟨by linarith only [a],by linarith only [hx,n]⟩,by linarith only [n],by linarith only [wy]⟩

theorem double_rows {w p : Pt} (del : ClosedDonor w p) :
    ModRow (lift w 1 0) p (lift w 1 0) ∧ ModRow p (lift w 1 0) p := by
  rcases del with ⟨rfl,_⟩|⟨rfl,_⟩
  · constructor
    · refine ⟨1,0,?_,?_⟩ <;> norm_num [lift] <;> ring
    · refine ⟨-1,0,?_,?_⟩ <;> norm_num [lift] <;> ring
  · constructor
    · refine ⟨1,-1,?_,?_⟩ <;> norm_num [lift] <;> ring
    · refine ⟨-1,1,?_,?_⟩ <;> norm_num [lift] <;> ring

/-- An entire open vertical interval of true retained endpoints is available. -/
theorem proper_old_pair {w p : Pt} (sw : params.strip w) (del : ClosedDonor w p) :
    ∃ a b : Pt, tag10Cell.contains a ∧ tag10Cell.contains b ∧ ModRow a p b ∧ a.2<b.2 := by
  let z := lift w 1 0
  obtain ⟨hz,lo,hi⟩ := twin_interior sw del
  norm_num [tag10Cell] at lo hi
  change 128400000000053/106000000000000<z.1+z.2 at lo
  change z.2<1/2 at hi
  let t := min (z.2-(-z.1+128400000000053/106000000000000)) (1/2-z.2)/2
  have l : 0<z.2-(-z.1+128400000000053/106000000000000) := by linarith only [lo]
  have h : 0<1/2-z.2 := by linarith only [hi]
  have pos : 0<t := by dsimp [t]; positivity
  have tl : t<z.2-(-z.1+128400000000053/106000000000000) := by
    dsimp [t]; linarith only [min_le_left (z.2-(-z.1+128400000000053/106000000000000)) (1/2-z.2),l]
  have th : t<1/2-z.2 := by
    dsimp [t]; linarith only [min_le_right (z.2-(-z.1+128400000000053/106000000000000)) (1/2-z.2),h]
  refine ⟨(z.1,z.2-t),(z.1,z.2+t),?_,?_,?_,by dsimp; linarith only [pos]⟩
  · refine ⟨hz,?_,?_⟩ <;> norm_num [tag10Cell] <;> linarith only [tl,th,pos]
  · refine ⟨hz,?_,?_⟩ <;> norm_num [tag10Cell] <;> linarith only [tl,th,pos]
  · obtain ⟨k,j,x,y⟩ := (double_rows del).1
    change z.1+z.1=2*p.1+k at x
    change z.2+z.2=2*p.2+j at y
    exact ⟨k,j,x,by dsimp; linarith only [y]⟩

/-- All old and new points in the existing finite window, plus a single restoration. -/
def kept (p : Pt) : Set Pt := {p} ∪ JointCornerMass.witness
def chordHeight (h : Pt → ℝ) (S : Set Pt) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ z∈S, ModRow x y z → chord x z≤h x+h z-2*h y

theorem forced_inversion {w p : Pt} (sw : params.strip w) (del : Donor w p)
    {h : Pt → ℝ} (hh : chordHeight h (kept p)) :
    h p=h (lift w 1 0) ∧
    ∃ q ∈ JointCornerMass.oldWitness, ∃ m ∈ JointCornerMass.newWitness,
      2*h m+chord p q≤h (lift w 1 0)+h q ∧ 2*h m<h (lift w 1 0)+h q := by
  let z := lift w 1 0
  have hp : p∈kept p := Or.inl rfl
  have old_mem {a : Pt} (qa : a∈JointCornerMass.oldWitness) : a∈kept p := Or.inr (Or.inl qa)
  have hz : z∈kept p := old_mem (cell_in_old (twin_interior sw del.closed))
  obtain ⟨r1,r2⟩ := double_rows del.closed
  have d1 := hh z hz p hp z hz r1
  have d2 := hh p hp z hz p hp r2
  simp only [chord,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at d1 d2
  have tie : h p=h z := by linarith only [d1,d2]
  refine ⟨tie,?_⟩
  have row : JointCornerRestoration.HasRetainedRow p := by
    rcases del with ⟨sc,rfl,cut⟩|⟨rfl,cut⟩
    · exact JointCornerRestoration.vertical_zero_cover sw sc cut
    · exact JointCornerRestoration.odd_notch_cover sw cut
  obtain ⟨q,hq,m,hm,x,y,sep⟩ := row
  have rm : ModRow p m q := ⟨0,0,by simpa using x,by simpa using y⟩
  have gain := hh p hp m (Or.inr (Or.inr hm)) q (old_mem hq) rm
  have gap : 0<chord p q := by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr sep.ne)) (sq_nonneg _)
  exact ⟨q,hq,m,hm,by linarith only [gain,tie],by linarith only [gain,tie,gap]⟩

#print axioms twin_interior
#print axioms proper_old_pair
#print axioms forced_inversion
end
end JointCornerTwin
