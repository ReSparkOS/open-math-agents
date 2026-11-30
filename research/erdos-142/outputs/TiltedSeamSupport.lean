import JointCornerSupportPrice
import JointCornerHull

/-! Exact supporting planes for every old cell after the tilted bottom cut. -/
namespace TiltedSeamSupport
open RefinedRowGeometry (Pt lift)
open JointCornerBase (params)
open private zero_sum from JointCornerSupportPrice
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

def Cell : Fin 12 → Pt → Prop
  | 0,p => ((1/2 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≤ p.2 ∧ p.2 ≤ (153/265 : ℝ)) ∧ ((153/265 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (571/530 : ℝ)) ∧ ((104848/93015 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (1101/530 : ℝ)) ∧ ((-129/200 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (1477/106 : ℝ))
  | 1,p => ((30600000000159/53000000000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((4100000000053/53000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (249999999999/500000000000 : ℝ)) ∧ ((57100000000053/53000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (321/265 : ℝ)) ∧ ((21925000000053/13250000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (586/265 : ℝ)) ∧ ((1980000000053/2120000000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (631899999997191/53000000000000 : ℝ))
  | 2,p => ((15299999999947/53000000000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((30600000000053/53000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (48900000000053/53000000000000 : ℝ)) ∧ ((57100000000053/53000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (321/265 : ℝ)) ∧ ((1499999999999/1000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (907/530 : ℝ)) ∧ ((29540000000053/2120000000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (603600000000689/26500000000000 : ℝ))
  | 3,p => ((3/4 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((22400000000053/106000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((128400000000053/106000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (1407/1060 : ℝ)) ∧ ((207900000000053/106000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (2467/1060 : ℝ)) ∧ ((18160000000053/4240000000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (47/4 : ℝ))
  | 4,p => ((877/1060 : ℝ) ≤ p.1 ∧ p.1 ≤ (18347199999981397/18603000000000000 : ℝ)) ∧ ((6345650000018603/18603000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((1407/1060 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (739/530 : ℝ)) ∧ ((571/265 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (43040049999981397/18603000000000000 : ℝ)) ∧ ((5395925000018603/715500000000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (12373/1060 : ℝ))
  | 5,p => ((1/4 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((75400000000053/106000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ)) ∧ ((128400000000053/106000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (1407/1060 : ℝ)) ∧ ((11328900000003869/7738000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (1937/1060 : ℝ)) ∧ ((73280000000053/4240000000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (99/4 : ℝ))
  | 6,p => ((347/1060 : ℝ) ≤ p.1 ∧ p.1 ≤ (9045699999981397/18603000000000000 : ℝ)) ∧ ((15647150000018603/18603000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ)) ∧ ((1407/1060 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (739/530 : ℝ)) ∧ ((877/530 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (33738549999981397/18603000000000000 : ℝ)) ∧ ((14697425000018603/715500000000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (26153/1060 : ℝ))
  | 7,p => ((1269/4240 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((23/100 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((73/100 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (877/1060 : ℝ)) ∧ ((21821/21200 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (1407/1060 : ℝ)) ∧ ((21/4 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (51731/4240 : ℝ))
  | 8,p => ((347/1060 : ℝ) ≤ p.1 ∧ p.1 ≤ (9045699999981397/18603000000000000 : ℝ)) ∧ ((6345650000018603/18603000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((877/1060 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (237/265 : ℝ)) ∧ ((306/265 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (24437049999981397/18603000000000000 : ℝ)) ∧ ((5753675000018603/715500000000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (12903/1060 : ℝ))
  | 9,p => ((4180000053/10600000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (3389/8480 : ℝ)) ∧ ((5243750053/10600000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((9480000053/10600000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (9754043500001358019/10864152000000000000 : ℝ)) ∧ ((6830000053/5300000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (7038005500001358019/5432076000000000000 : ℝ)) ∧ ((5074300053/424000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (128319999947/10600000000 : ℝ))
  | 10,p => ((4180000053/10600000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (3389/8480 : ℝ)) ∧ ((10543750053/10600000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ)) ∧ ((14780000053/10600000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (15186119500001358019/10864152000000000000 : ℝ)) ∧ ((9480000053/5300000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (9754043500001358019/5432076000000000000 : ℝ)) ∧ ((10374300053/424000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (260819999947/10600000000 : ℝ))
  | 11,p => ((9480000053/10600000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (7629/8480 : ℝ)) ∧ ((5243750053/10600000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((14780000053/10600000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (15186119500001358019/10864152000000000000 : ℝ)) ∧ ((12130000053/5300000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (12470081500001358019/5432076000000000000 : ℝ)) ∧ ((4862300053/424000000 : ℝ) ≤ (25*p.2-p.1) ∧ (25*p.2-p.1) ≤ (123019999947/10600000000 : ℝ))

private theorem low_or {p : Pt} (hp : p∈JointCornerMass.oldWitness) :
    1/2<p.1 ∨ 1/2<p.2 ∨ 73/100<p.1+p.2 := by
  rcases (JointCornerMass.old_mem hp).1 with hp|⟨w,i,j,hq,rfl⟩
  · rcases hp.2.2 with h|h|h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.2.1)
  · rcases hq with ⟨hs,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,sc⟩⟩
    · apply Or.inl
      have t := hs.1.1
      norm_num [lift]; linarith only [t]
    · apply Or.inr ∘ Or.inl
      have t := hs.1.2.2.1
      norm_num [lift]; linarith only [t]
    · exact Or.inr (Or.inr (zero_sum hs sc))

theorem covered {p : Pt} (hp : p∈JointCornerMass.witness) (cost : (p.1-129/200)/25<p.2) :
    ∃ i, Cell i p := by
  rcases hp with h|h
  · obtain ⟨i,hi⟩ := JointCornerGeometry.old_covered (JointCornerMass.old_mem h)
    have low := low_or h
    fin_cases i
    · refine ⟨0,?_⟩
      change JointCornerCells.OldHull 0 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost]
    · refine ⟨1,?_⟩
      change JointCornerCells.OldHull 1 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost]
    · refine ⟨2,?_⟩
      change JointCornerCells.OldHull 2 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost]
    · refine ⟨3,?_⟩
      change JointCornerCells.OldHull 3 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost]
    · refine ⟨4,?_⟩
      change JointCornerCells.OldHull 4 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost]
    · refine ⟨5,?_⟩
      change JointCornerCells.OldHull 5 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost]
    · refine ⟨6,?_⟩
      change JointCornerCells.OldHull 6 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost]
    · refine ⟨7,?_⟩
      change JointCornerCells.OldHull 7 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      have q : (73/100:ℝ)<p.1+p.2 := by rcases low with a|a|a <;> linarith only [a,X,Y]
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost,q]
    · refine ⟨8,?_⟩
      change JointCornerCells.OldHull 8 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      have q : (73/100:ℝ)<p.1+p.2 := by rcases low with a|a|a <;> linarith only [a,X,Y]
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,cost,q]

  · obtain ⟨w,i,j,ht,tg,rfl⟩ := JointCornerFrame.patch_of_raw (JointCornerMass.new_mem h)
    obtain ⟨hu,wx,wy,wl,wr⟩ := ht
    rcases tg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨9,?_⟩
      dsimp [JointCornerFrame.A,JointCornerFrame.η,JointCornerFrame.cap,JointCornerFrame.level,JointCornerFrame.D] at wx wy wl wr
      norm_num [Cell,lift] at cost ⊢
      repeat' apply And.intro
      all_goals linarith only [wx,wy,wl,wr,cost]
    · refine ⟨10,?_⟩
      dsimp [JointCornerFrame.A,JointCornerFrame.η,JointCornerFrame.cap,JointCornerFrame.level,JointCornerFrame.D] at wx wy wl wr
      norm_num [Cell,lift] at cost ⊢
      repeat' apply And.intro
      all_goals linarith only [wx,wy,wl,wr,cost]
    · refine ⟨11,?_⟩
      dsimp [JointCornerFrame.A,JointCornerFrame.η,JointCornerFrame.cap,JointCornerFrame.level,JointCornerFrame.D] at wx wy wl wr
      norm_num [Cell,lift] at cost ⊢
      repeat' apply And.intro
      all_goals linarith only [wx,wy,wl,wr,cost]

#print axioms covered
end
end TiltedSeamSupport
