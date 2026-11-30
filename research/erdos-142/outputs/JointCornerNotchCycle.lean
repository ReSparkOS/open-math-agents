import JointCornerMass

/-! Direct all-height obstruction on a positive-area region of the discarded notch. -/
namespace JointCornerNotchCycle
open RefinedRowGeometry (Pt ModRow lift)
open JointCornerBase (params)
open private leftCell from JointCornerMass
noncomputable section
set_option maxHeartbeats 2000000

def zone (p : Pt) : Prop :=
  2311886/1581255<2*p.1+p.2 ∧ 128400000000053/106000000000000<p.1+p.2 ∧
  p.1<46313067500023086323/184690584000000000000 ∧ p.2<6249999999987/6500000000000

theorem restored_notch {p : Pt} (h : zone p) : ∃ w, params.strip w ∧ p=lift w 0 1 ∧
    2*p.1+p.2<11328900000003869/7738000000000000 := by
  rcases h with ⟨a,b,c,d⟩
  refine ⟨(2*p.1,2*p.2-1),?_,?_,?_⟩
  · dsimp [JointRidgeParameters.Data.strip,RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.n,
      JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,
      JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.a,
      RefinedRowGeometry.a,params]
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,Or.inl ?_⟩ <;> linarith only [a,b,c,d]
  · ext <;> simp [lift]
  · linarith only [a,b,c,d]

private def v : Fin 15 → Pt → Pt
  | 0,p => (p.1+(0),p.2+(0))
  | 1,p => (p.1+(1/17),p.2+(-1/13))
  | 2,p => (p.1+(2/17),p.2+(-2/13))
  | 3,p => (p.1+(7/34),p.2+(-4/13))
  | 4,p => (p.1+(7/34),p.2+(-3/13))
  | 5,p => (p.1+(5/17),p.2+(-12/13))
  | 6,p => (p.1+(6/17),p.2+(-7/13))
  | 7,p => (p.1+(7/17),p.2+(-6/13))
  | 8,p => (p.1+(1/2),p.2+(-11/13))
  | 9,p => (p.1+(9/17),p.2+(-10/13))
  | 10,p => (p.1+(9/17),p.2+(-7/13))
  | 11,p => (p.1+(19/34),p.2+(-9/13))
  | 12,p => (p.1+(10/17),p.2+(-8/13))
  | 13,p => (p.1+(11/17),p.2+(-6/13))
  | 14,p => (p.1+(12/17),p.2+(-10/13))

private theorem member {p : Pt} (h : zone p) (i : Fin 15) : v i p∈({p} ∪ JointCornerMass.witness) := by
  obtain ⟨a,b,c,d⟩ := h
  fin_cases i
  · exact Or.inl (by simp [v])
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(15299999999947/53000000000000),(11199999999947/26500000000000),(-2),(1499999999999/1000000000000),(-1),(321/265)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(15299999999947/53000000000000),(11199999999947/26500000000000),(-2),(1499999999999/1000000000000),(-1),(321/265)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(11199999999947/26500000000000),(1/2),(-1),(57100000000053/53000000000000),(-1),(321/265)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(11199999999947/26500000000000),(1/2),(-1),(57100000000053/53000000000000),(-1),(321/265)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(1/2),(193/351),(-2),(104848/93015),(-1),(571/530)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(153/265),(1),(0),(0),(-1),(571/530)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(30600000000159/53000000000000),(18850000000053/26500000000000),(-1),(57100000000053/53000000000000),(0),(249999999999/500000000000)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(153/265),(1),(0),(0),(-1),(571/530)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(153/265),(1),(0),(0),(-1),(571/530)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(18850000000053/26500000000000),(1),(-1),(57100000000053/53000000000000),(-1),(321/265)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(18850000000053/26500000000000),(1),(-1),(57100000000053/53000000000000),(-1),(321/265)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(18850000000053/26500000000000),(1),(-1),(57100000000053/53000000000000),(-1),(321/265)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inr
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨leftCell 1 0,by simp [JointCornerMass.triangles],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨(18850000000053/26500000000000),(1),(-1),(57100000000053/53000000000000),(-1),(321/265)⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩

/-- No height, including an unbounded or nonmeasurable one, can increase strictly on all proper rows. -/
theorem no_strict_height {p : Pt} (hp : zone p) :
    ¬∃ h : Pt→ℝ, ∀ x∈({p} ∪ JointCornerMass.witness), ∀ y∈({p} ∪ JointCornerMass.witness),
      ∀ z∈({p} ∪ JointCornerMass.witness), ModRow x y z → x≠z → 2*h y<h x+h z := by
  rintro ⟨h,g⟩
  have r0 : 2*h (v 0 p)<h (v 6 p)+h (v 13 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨1,-1,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r1 : 2*h (v 1 p)<h (v 0 p)+h (v 2 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r2 : 2*h (v 2 p)<h (v 10 p)+h (v 14 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨1,-1,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r3 : 2*h (v 3 p)<h (v 1 p)+h (v 6 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r4 : 2*h (v 4 p)<h (v 0 p)+h (v 7 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r5 : 2*h (v 5 p)<h (v 1 p)+h (v 9 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,1,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r6 : 2*h (v 6 p)<h (v 4 p)+h (v 8 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r7 : 2*h (v 7 p)<h (v 2 p)+h (v 14 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r8 : 2*h (v 8 p)<h (v 5 p)+h (v 14 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r9 : 2*h (v 9 p)<h (v 8 p)+h (v 11 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r10 : 2*h (v 10 p)<h (v 0 p)+h (v 1 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨-1,1,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r11 : 2*h (v 11 p)<h (v 9 p)+h (v 12 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨0,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r12 : 2*h (v 12 p)<h (v 1 p)+h (v 2 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨-1,1,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r13 : 2*h (v 13 p)<h (v 0 p)+h (v 5 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨-1,0,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.fst he
      norm_num [v] at e
  have r14 : 2*h (v 14 p)<h (v 3 p)+h (v 4 p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨-1,1,?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.snd he
      norm_num [v] at e
  linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14]

private def strips : List RationalTrapezoidMass.Cell :=
  [⟨79144850000316251/316251000000000000,158591599999683749/632502000000000000,-2,2311886/1581255,0,6249999999987/6500000000000⟩,
   ⟨158591599999683749/632502000000000000,46313067500023086323/184690584000000000000,-1,128400000000053/106000000000000,0,6249999999987/6500000000000⟩]

theorem zone_area :
    ENNReal.ofReal (17084623187155120840734016605204017/68221223636522112000000000000000000000000 : ℝ) ≤ MeasureTheory.volume {p | zone p} := by
  have valid : strips.all (fun c => decide c.valid)=true := by decide +kernel
  have apart : strips.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have size : RationalTrapezoidMass.mass strips=17084623187155120840734016605204017/68221223636522112000000000000000000000000 := by decide +kernel
  have subset : RationalTrapezoidMass.window strips ⊆ {p | zone p} := by
    intro p h
    obtain ⟨c,hc,hh⟩ := RationalTrapezoidMass.mem_window_iff.mp h
    simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    all_goals
      rcases hh with ⟨⟨l,r⟩,lo,hi⟩
      norm_num at l r lo hi
      change zone p
      unfold zone
      exact ⟨by linarith only [l,r,lo,hi],by linarith only [l,r,lo,hi],
        by linarith only [l,r,lo,hi],by linarith only [l,r,lo,hi]⟩
  have volume := RationalTrapezoidMass.volume_window strips
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp valid c hc)) apart
  have le := MeasureTheory.measure_mono (μ:=MeasureTheory.volume) subset
  rw [volume,size] at le
  norm_num at le ⊢
  exact le

#print axioms restored_notch
#print axioms no_strict_height
#print axioms zone_area
end
end JointCornerNotchCycle
