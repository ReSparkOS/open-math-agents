import RisingSeamSupport

/-! Exact modular exclusion for sums of two clipped old points. -/
namespace RisingSeamSeparation
open RefinedRowGeometry (Pt)
open RisingSeamSupport (Cell)
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

def Base (w : Pt) := 1/2<w.1 ∧ 2*w.1+w.2<4321967500001358019/2716038000000000000 ∧ 0<w.2 ∧ w.2<2/25

private theorem base_support {p : Pt} (h : Base p) :
    ((1/2 : ℝ) < p.1 ∧ p.1 < (4321967500001358019/5432076000000000000 : ℝ)) ∧ ((0 : ℝ) < p.2 ∧ p.2 < (2/25 : ℝ)) ∧ ((1/2 : ℝ) < (p.1+p.2) ∧ (p.1+p.2) < (4539250540001358019/5432076000000000000 : ℝ)) ∧ ((1 : ℝ) < (2*p.1+p.2) ∧ (2*p.1+p.2) < (4321967500001358019/2716038000000000000 : ℝ)) := by
  obtain ⟨a,b,c,d⟩ := h
  repeat' apply And.intro
  all_goals linarith only [a,b,c,d]

private theorem step0 {j : Fin 12} {p q w : Pt} (hp : Cell 0 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.2.1,hq.2.2.2.1,t.2.2.2.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.2.1,hq.2.2.2.1,t.2.2.2.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]

private theorem step1 {j : Fin 12} {p q w : Pt} (hp : Cell 1 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]

private theorem step2 {j : Fin 12} {p q w : Pt} (hp : Cell 2 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.2.1,hq.2.2.2.1,t.2.2.2.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]

private theorem step3 {j : Fin 12} {p q w : Pt} (hp : Cell 3 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]

private theorem step4 {j : Fin 12} {p q w : Pt} (hp : Cell 4 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]

private theorem step5 {j : Fin 12} {p q w : Pt} (hp : Cell 5 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.2.1,hq.2.2.2.1,t.2.2.2.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]

private theorem step6 {j : Fin 12} {p q w : Pt} (hp : Cell 6 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]

private theorem step7 {j : Fin 12} {p q w : Pt} (hp : Cell 7 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]

private theorem step8 {j : Fin 12} {p q w : Pt} (hp : Cell 8 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]

private theorem step9 {j : Fin 12} {p q w : Pt} (hp : Cell 9 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.2.1.1,hq.2.2.1.1,t.2.2.1.2, ex, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]

private theorem step10 {j : Fin 12} {p q w : Pt} (hp : Cell 10 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · linarith only [hp.2.1.1,hq.2.1.1,t.2.1.2, ey]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]

private theorem step11 {j : Fin 12} {p q w : Pt} (hp : Cell 11 p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.2.1.2,hq.2.2.1.2,t.2.2.1.1, ex, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.1.2,hq.1.2,t.1.1, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · linarith only [hp.1.1,hq.1.1,t.1.2, ex]
  · exact skip ⟨rfl,rfl⟩
  · linarith only [hp.2.1.2,hq.2.1.2,t.2.1.1, ey]

theorem excluded {p q w : Pt} {i j : Fin 12} (hp : Cell i p) (hq : Cell j q) (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False := by
  fin_cases i
  · exact step0 hp hq hw hk hl skip ex ey
  · exact step1 hp hq hw hk hl skip ex ey
  · exact step2 hp hq hw hk hl skip ex ey
  · exact step3 hp hq hw hk hl skip ex ey
  · exact step4 hp hq hw hk hl skip ex ey
  · exact step5 hp hq hw hk hl skip ex ey
  · exact step6 hp hq hw hk hl skip ex ey
  · exact step7 hp hq hw hk hl skip ex ey
  · exact step8 hp hq hw hk hl skip ex ey
  · exact step9 hp hq hw hk hl skip ex ey
  · exact step10 hp hq hw hk hl skip ex ey
  · exact step11 hp hq hw hk hl skip ex ey

#print axioms excluded
end
end RisingSeamSeparation
