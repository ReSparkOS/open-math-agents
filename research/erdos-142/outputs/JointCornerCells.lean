import Mathlib.Tactic

/-! Rational support bounds for the old pieces and the open upper-corner triangle. -/
namespace JointCornerCells
abbrev Pt := ℝ × ℝ
noncomputable section

def A : ℝ := 209/265
def D : ℝ := 9/848
def η : ℝ := 1/100000000
def cap : ℝ := 37801900001358019/2716038000000000000
def v (p : Pt) : ℝ := p.1+p.2-(1+A)
def Tri (p : Pt) : Prop := p.1<A+D ∧ p.2<1 ∧ 1+A+η<p.1+p.2 ∧ (p.1-A)+v p<cap

def OldHull : Fin 9 → Pt → Prop
  | 0, p => ((1/2 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≤ p.2 ∧ p.2 ≤ (153/265 : ℝ)) ∧ ((153/265 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (571/530 : ℝ)) ∧ ((104848/93015 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (1101/530 : ℝ))
  | 1, p => ((30600000000159/53000000000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((4100000000053/53000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (249999999999/500000000000 : ℝ)) ∧ ((57100000000053/53000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (321/265 : ℝ)) ∧ ((21925000000053/13250000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (586/265 : ℝ))
  | 2, p => ((15299999999947/53000000000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((30600000000053/53000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (48900000000053/53000000000000 : ℝ)) ∧ ((57100000000053/53000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (321/265 : ℝ)) ∧ ((1499999999999/1000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (907/530 : ℝ))
  | 3, p => ((3/4 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((22400000000053/106000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((128400000000053/106000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (1407/1060 : ℝ)) ∧ ((207900000000053/106000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (2467/1060 : ℝ))
  | 4, p => ((877/1060 : ℝ) ≤ p.1 ∧ p.1 ≤ (18347199999981397/18603000000000000 : ℝ)) ∧ ((6345650000018603/18603000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((1407/1060 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (739/530 : ℝ)) ∧ ((571/265 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (43040049999981397/18603000000000000 : ℝ))
  | 5, p => ((1/4 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((75400000000053/106000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ)) ∧ ((128400000000053/106000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (1407/1060 : ℝ)) ∧ ((11328900000003869/7738000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (1937/1060 : ℝ))
  | 6, p => ((347/1060 : ℝ) ≤ p.1 ∧ p.1 ≤ (9045699999981397/18603000000000000 : ℝ)) ∧ ((15647150000018603/18603000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ)) ∧ ((1407/1060 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (739/530 : ℝ)) ∧ ((877/530 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (33738549999981397/18603000000000000 : ℝ))
  | 7, p => ((1269/4240 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((22400000000053/106000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((18/25 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (877/1060 : ℝ)) ∧ ((107125000000053/106000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (1407/1060 : ℝ))
  | 8, p => ((347/1060 : ℝ) ≤ p.1 ∧ p.1 ≤ (9045699999981397/18603000000000000 : ℝ)) ∧ ((6345650000018603/18603000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((877/1060 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (237/265 : ℝ)) ∧ ((306/265 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (24437049999981397/18603000000000000 : ℝ))

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
private theorem triangle_projections {w : Pt} (h : Tri w) :
    ((4180000053/5300000000 : ℝ) < w.1 ∧ w.1 < (3389/4240 : ℝ)) ∧ ((5243750053/5300000000 : ℝ) < w.2 ∧ w.2 < (1 : ℝ)) ∧ ((9480000053/5300000000 : ℝ) < (w.1+w.2) ∧ (w.1+w.2) < (9754043500001358019/5432076000000000000 : ℝ)) ∧ ((6830000053/2650000000 : ℝ) < (2*w.1+w.2) ∧ (2*w.1+w.2) < (7038005500001358019/2716038000000000000 : ℝ)) := by
  rcases h with ⟨hx,hy,hs,hk⟩
  dsimp [A,D,η,v,cap] at *
  repeat' apply And.intro
  all_goals linarith only [hx,hy,hs,hk]

private theorem residual_projections {m e : Pt} (hm : Tri m) (he : Tri e)
    (bad : v e < 2*v m) :
    ((2061875053/2650000000 : ℝ) < (2*m.1-e.1) ∧ (2*m.1-e.1) < (4292499947/5300000000 : ℝ)) ∧ ((2593750053/2650000000 : ℝ) < (2*m.2-e.2) ∧ (2*m.2-e.2) < (5356249947/5300000000 : ℝ)) ∧ ((474/265 : ℝ) < ((2*m.1-e.1)+(2*m.2-e.2)) ∧ ((2*m.1-e.1)+(2*m.2-e.2)) < (92375899487565623/51246000000000000 : ℝ)) ∧ ((6801875053/2650000000 : ℝ) < (2*(2*m.1-e.1)+(2*m.2-e.2)) ∧ (2*(2*m.1-e.1)+(2*m.2-e.2)) < (66752899487565623/25623000000000000 : ℝ)) := by
  rcases hm with ⟨mx,my,ms,mk⟩
  rcases he with ⟨ex,ey,es,ek⟩
  dsimp [A,D,η,v,cap] at *
  repeat' apply And.intro
  all_goals linarith only [mx,my,ms,mk,ex,ey,es,ek,bad]

private theorem no_sum0 {j : Fin 9} {p z w : Pt} (hp : OldHull 0 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.2.2.2.1, hz.2.2.2.1, t.2.2.2.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.2.2.2.1, hz.2.2.2.1, t.2.2.2.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix0 {p e m : Pt} (hp : OldHull 0 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.2.2.1.2, r.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

private theorem no_sum1 {j : Fin 9} {p z w : Pt} (hp : OldHull 1 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix1 {p e m : Pt} (hp : OldHull 1 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.2.2.1.2, r.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

private theorem no_sum2 {j : Fin 9} {p z w : Pt} (hp : OldHull 2 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.2.2.2.1, hz.2.2.2.1, t.2.2.2.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.1, hz.2.2.1.1, t.2.2.1.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.1, hz.2.2.1.1, t.2.2.1.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix2 {p e m : Pt} (hp : OldHull 2 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.2.1.1, r.2.1.2, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.2.1.1, r.2.1.2, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

private theorem no_sum3 {j : Fin 9} {p z w : Pt} (hp : OldHull 3 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix3 {p e m : Pt} (hp : OldHull 3 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.2.2.1.2, r.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

private theorem no_sum4 {j : Fin 9} {p z w : Pt} (hp : OldHull 4 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix4 {p e m : Pt} (hp : OldHull 4 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.2.2.1.2, r.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

private theorem no_sum5 {j : Fin 9} {p z w : Pt} (hp : OldHull 5 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.2.2.2.1, hz.2.2.2.1, t.2.2.2.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.1, hz.2.2.1.1, t.2.2.1.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix5 {p e m : Pt} (hp : OldHull 5 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.2.1.1, r.2.1.2, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.2.1.1, r.2.1.2, ey]
  · linarith only [hp.2.2.1.2, r.2.2.1.1, ex, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

private theorem no_sum6 {j : Fin 9} {p z w : Pt} (hp : OldHull 6 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix6 {p e m : Pt} (hp : OldHull 6 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.2.1.1, r.2.1.2, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.2.1.1, r.2.1.2, ey]
  · linarith only [hp.2.2.1.2, r.2.2.1.1, ex, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

private theorem no_sum7 {j : Fin 9} {p z w : Pt} (hp : OldHull 7 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.1, hz.2.2.1.1, t.2.2.1.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.1, hz.2.2.1.1, t.2.2.1.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix7 {p e m : Pt} (hp : OldHull 7 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.2.2.1.2, r.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.2.1.1, r.2.1.2, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

private theorem no_sum8 {j : Fin 9} {p z w : Pt} (hp : OldHull 8 p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.1, hz.2.2.1.1, t.2.2.1.2, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.1, hz.1.1, t.1.2, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.1.1, hz.2.1.1, t.2.1.2, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.2.2.1.2, hz.2.2.1.2, t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, hz.2.1.2, t.2.1.1, ey]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]
  · linarith only [hp.1.2, hz.1.2, t.1.1, ex]

private theorem mix8 {p e m : Pt} (hp : OldHull 8 p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
  · linarith only [hp.2.2.1.2, r.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.2.1.1, r.2.1.2, ey]
  · linarith only [hp.2.1.2, r.2.1.1, ey]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.1, r.1.2, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · linarith only [hp.1.2, r.1.1, ex]
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid
  · norm_num at valid

theorem no_old_sum {i j : Fin 9} {p z w : Pt} (hp : OldHull i p) (hz : OldHull j z)
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False := by
  fin_cases i
  · exact no_sum0 hp hz hw hk hl ex ey
  · exact no_sum1 hp hz hw hk hl ex ey
  · exact no_sum2 hp hz hw hk hl ex ey
  · exact no_sum3 hp hz hw hk hl ex ey
  · exact no_sum4 hp hz hw hk hl ex ey
  · exact no_sum5 hp hz hw hk hl ex ey
  · exact no_sum6 hp hz hw hk hl ex ey
  · exact no_sum7 hp hz hw hk hl ex ey
  · exact no_sum8 hp hz hw hk hl ex ey

theorem mixed_gain {i : Fin 9} {p e m : Pt} (hp : OldHull i p)
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e := by
  fin_cases i
  · exact mix0 hp he hm hs ht hk hl valid ex ey
  · exact mix1 hp he hm hs ht hk hl valid ex ey
  · exact mix2 hp he hm hs ht hk hl valid ex ey
  · exact mix3 hp he hm hs ht hk hl valid ex ey
  · exact mix4 hp he hm hs ht hk hl valid ex ey
  · exact mix5 hp he hm hs ht hk hl valid ex ey
  · exact mix6 hp he hm hs ht hk hl valid ex ey
  · exact mix7 hp he hm hs ht hk hl valid ex ey
  · exact mix8 hp he hm hs ht hk hl valid ex ey

#print axioms no_old_sum
#print axioms mixed_gain

end
end JointCornerCells
