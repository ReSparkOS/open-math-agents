import FlatCornerFootprint

/-! Physical old/new returns that obstruct an extra zero tag. All paths
use fixed ordinary representatives and the actual modular-row predicate. -/
namespace FlatZeroReturnPaths
open FlatCornerGeometry FlatCornerTile Set Filter Topology
noncomputable section
set_option maxHeartbeats 4000000

def base (p : Pt) : Pt := (1-p.1,1-7/12+p.1+p.2)
def pole : ℝ := 7/12-2*ξ
def cost (x : ℝ) : ℝ := min (x/4) (1/16)
def top (x t : ℝ) : Pt := (x/2-t,roof (x/2)-2*t)
def child (t : ℝ) (p : Pt) : Pt := ((pole+p.1)/2,p.2/2-t)
def quarter (x t : ℝ) : Pt := (x/2-t,1/4-t)
def bottom (x t : ℝ) : Pt := (x,ε+t)

def partner (i : ℤ) (e r : Pt) : Pt :=
  (1/2+i/2-r.1+e.1/2,(1-7/12)/2+r.1+r.2-(e.1+e.2)/2)

def Leg (x : ℝ) (i : ℤ) (e r : Pt) : Prop :=
  ∃ p, P p ∧ strip (base r) ∧ ModRow p (lift (base r) 1 0) (lift (base e) i 0) ∧
    cost x < |p.1-(lift (base e) i 0).1|

def StrictLeg (x : ℝ) (i : ℤ) (e r : Pt) : Prop :=
  P (partner i e r) ∧ strip (base r) ∧
    cost x < |(partner i e r).1-(lift (base e) i 0).1|

private def Good (r : Pt) : Prop :=
  0<r.1 ∧ r.1<1/2 ∧ ε<r.2 ∧ r.2<3/8 ∧ r.1+r.2<7/12 ∧
  (r.2<1/4 ∨ r.2-1/4+(1/12+ξ-δ)<r.1)

theorem strip_base (r : Pt) : strip (base r) ↔ Good r := by
  simp only [strip,Good,base,unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n]
  unfold ε at *
  constructor
  · rintro ⟨⟨u₁,u₂,u₃,u₄⟩,g,h,j,choice⟩
    rcases choice with c|c <;> exact
      ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by first | (left;linarith) | (right;linarith)⟩
  · rintro ⟨u₁,u₂,u₃,u₄,u₅,choice⟩
    rcases choice with c|c <;> exact
      ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith,by linarith,
        by first | (left;linarith) | (right;linarith)⟩

theorem partner_row (i : ℤ) (e r : Pt) :
    ModRow (partner i e r) (lift (base r) 1 0) (lift (base e) i 0) := by
  refine ⟨i-1,0,?_,?_⟩ <;>
    simp [partner,base,lift,RefinedRowGeometry.lift] <;> ring

private def Low (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<29/24 ∧
  1/2<p.1 ∧ 7/12<p.1+p.2 ∧ p.1+p.2<13/12 ∧ δ<p.1-1/2+(p.1+p.2-7/12)
private def High (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<29/24 ∧
  1/2<p.1 ∧ p.2<1/2-ξ ∧ 13/12+ε<p.1+p.2

private theorem low_old {p : Pt} (hp : Low p) : P p := ⟨hp.1,hp.2.1,Or.inl hp.2.2⟩
private theorem high_old {p : Pt} (hp : High p) : P p := ⟨hp.1,hp.2.1,Or.inr (Or.inl hp.2.2)⟩

private theorem make_leg {x : ℝ} {i : ℤ} {e r : Pt} (hs : Good r)
    (hp : P (partner i e r)) (hc : cost x < |(partner i e r).1-(lift (base e) i 0).1|) :
    StrictLeg x i e r := ⟨hp,(strip_base r).2 hs,hc⟩

theorem StrictLeg.leg {x : ℝ} {i : ℤ} {e r : Pt} (hr : StrictLeg x i e r) :
    Leg x i e r := ⟨partner i e r,hr.1,hr.2.1,partner_row i e r,hr.2.2⟩

private theorem roof_bounds {x : ℝ} (hx : 0<x) (hX : x<1/2) :
    1/4≤roof (x/2) ∧ roof (x/2)≤3/8 ∧ roof (x/2)≤7/12-x/2 ∧
    (roof (x/2)≤1/4 ∨ roof (x/2)≤1/4+x/2-(1/12+ξ-δ)) := by
  unfold roof shoulder
  constructor
  · exact le_min (by linarith) (le_min (by norm_num) (le_max_left _ _))
  constructor
  · exact (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨min_le_left _ _,?_⟩
  exact le_max_iff.mp ((min_le_right _ _).trans (min_le_right _ _))

/-- The four bounds on t describe genuine open paths. The upper endpoint must
merely be tested for strip membership; it need not satisfy the old score. -/
theorem five_strict_returns {x y t : ℝ} (hq : strip (base (x,y))) (ht : 0<t)
    (ta : t<x/100) (tn : t<(y-ε)/10) (te : t<ε/10) :
    StrictLeg x 0 (x,y) (top x t) ∧
    StrictLeg x 1 (top x t) (child t (top x t)) ∧
    StrictLeg x 1 (child t (top x t)) (child t (child t (top x t))) ∧
    StrictLeg x 0 (x,y) (quarter x t) ∧
    StrictLeg x 1 (quarter x t) (bottom x t) := by
  obtain ⟨xa,xA,yn,yN,_,_⟩ := (strip_base _).1 hq
  change 0<x at xa
  change x<1/2 at xA
  change ε<y at yn
  change y<3/8 at yN
  obtain ⟨ml,mH,ms,mr⟩ := roof_bounds xa xA
  generalize mm : roof (x/2) = m at ml mH ms mr
  have ca := min_le_left (x/4) (1/16:ℝ)
  have cb := min_le_right (x/4) (1/16:ℝ)
  change cost x≤x/4 at ca
  change cost x≤1/16 at cb
  dsimp [ε] at te tn yn
  constructor
  · apply make_leg
    · dsimp [Good,top]; rw [mm]; dsimp [ε,ξ,δ] at mr ⊢
      refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
      rcases mr with z|z
      · left; linarith
      · right; linarith
    · apply low_old
      dsimp [Low,partner,top,unitOpen,RefinedRowGeometry.unitOpen,δ]
      rw [mm]
      repeat' first | apply And.intro | linarith
    · apply lt_of_lt_of_le _ (le_abs_self _)
      dsimp [partner,top,lift,RefinedRowGeometry.lift,base]; linarith
  constructor
  · apply make_leg
    · dsimp [Good,child,top,pole,ξ,ε]; rw [mm]
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,Or.inl (by linarith)⟩
    · apply high_old
      dsimp [High,partner,child,top,pole,ξ,ε,unitOpen,RefinedRowGeometry.unitOpen]
      rw [mm]; repeat' first | apply And.intro | linarith
    · apply lt_of_lt_of_le _ (neg_le_abs _)
      dsimp [partner,child,top,lift,RefinedRowGeometry.lift,base,pole,ξ,ε]; linarith
  constructor
  · apply make_leg
    · dsimp [Good,child,top,pole,ξ,ε]; rw [mm]
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,Or.inl (by linarith)⟩
    · apply high_old
      dsimp [High,partner,child,top,pole,ξ,ε,unitOpen,RefinedRowGeometry.unitOpen]
      rw [mm]; repeat' first | apply And.intro | linarith
    · apply lt_of_lt_of_le _ (neg_le_abs _)
      dsimp [partner,child,top,lift,RefinedRowGeometry.lift,base,pole,ξ,ε]; linarith
  constructor
  · apply make_leg
    · dsimp [Good,quarter,ε]
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,Or.inl (by linarith)⟩
    · apply low_old
      dsimp [Low,partner,quarter,unitOpen,RefinedRowGeometry.unitOpen,δ]
      repeat' first | apply And.intro | linarith
    · apply lt_of_lt_of_le _ (le_abs_self _)
      dsimp [partner,quarter,lift,RefinedRowGeometry.lift,base]; linarith
  · apply make_leg
    · dsimp [Good,bottom,ε]
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,Or.inl (by linarith)⟩
    · apply high_old
      dsimp [High,partner,quarter,bottom,unitOpen,RefinedRowGeometry.unitOpen,ξ,ε]
      repeat' first | apply And.intro | linarith
    · apply lt_of_lt_of_le _ (neg_le_abs _)
      dsimp [partner,quarter,bottom,lift,RefinedRowGeometry.lift,base]; linarith

theorem five_returns {x y t : ℝ} (hq : strip (base (x,y))) (ht : 0<t)
    (ta : t<x/100) (tn : t<(y-ε)/10) (te : t<ε/10) :
    Leg x 0 (x,y) (top x t) ∧
    Leg x 1 (top x t) (child t (top x t)) ∧
    Leg x 1 (child t (top x t)) (child t (child t (top x t))) ∧
    Leg x 0 (x,y) (quarter x t) ∧
    Leg x 1 (quarter x t) (bottom x t) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := five_strict_returns hq ht ta tn te
  exact ⟨h₁.leg,h₂.leg,h₃.leg,h₄.leg,h₅.leg⟩

private theorem isOpen_old : IsOpen {p : Pt | P p} := by
  simp only [P,unitOpen,RefinedRowGeometry.unitOpen,Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply IsOpen.inter | apply IsOpen.union
  all_goals apply isOpen_lt <;> fun_prop

private theorem isOpen_strip : IsOpen {p : Pt | strip p} := by
  simp only [strip,unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,
    Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply IsOpen.inter | apply IsOpen.union
  all_goals apply isOpen_lt <;> fun_prop

theorem isOpen_strict (x : ℝ) (i : ℤ) (e : Pt) :
    IsOpen {r : Pt | StrictLeg x i e r} := by
  have h₁ : Continuous (partner i e) := by unfold partner; fun_prop
  have h₂ : Continuous base := by unfold base; fun_prop
  change IsOpen ((partner i e ⁻¹' {p | P p}) ∩ ((base ⁻¹' {u | strip u}) ∩
    {r | cost x < |(partner i e r).1-(lift (base e) i 0).1|}))
  exact (isOpen_old.preimage h₁).inter ((isOpen_strip.preimage h₂).inter
    (isOpen_lt continuous_const (by fun_prop)))

theorem last_neighborhood {x y t : ℝ} (hq : strip (base (x,y))) (ht : 0<t)
    (ta : t<x/100) (tn : t<(y-ε)/10) (te : t<ε/10) :
    ∀ᶠ r in nhds (bottom x t), Leg x 1 (quarter x t) r := by
  obtain ⟨_,_,_,_,h₅⟩ := five_strict_returns hq ht ta tn te
  have near := (isOpen_strict x 1 (quarter x t)).mem_nhds h₅
  exact Filter.mem_of_superset near (fun p hp => StrictLeg.leg hp)

#print axioms partner_row
#print axioms five_returns
#print axioms last_neighborhood
end
end FlatZeroReturnPaths
