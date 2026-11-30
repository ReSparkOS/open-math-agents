import FourthHingeScore

/-! Rational inequalities at the fourth sheet above the jointly optimized ridge. -/
namespace FourthJointPatch
noncomputable section

def D : ℝ := 5/846
def C : ℝ := 33010000002023/4046000000000000
def η : ℝ := 1/100000000
def δ : ℝ := 1/1000000000
def lam : ℝ := 269/500
def gamma : ℝ := (2*lam+1)/4
def threshold : ℝ := lam*D+(1-lam)*C/4
def raw (s v : ℝ) : ℝ := lam*s+(1-lam)*v-threshold
def hinge (s v : ℝ) : ℝ := max 0 (raw s v)
def patch (s v : ℝ) : Prop := s<D ∧ η<v ∧ v<s ∧ s+v<C
def extra (s v : ℝ) : Prop := patch s v ∧ δ<raw s v ∧ C/2+δ<gamma*s+(1-gamma)*v

theorem range_hinge {s v : ℝ} (h : patch s v) : 0≤hinge s v ∧ hinge s v≤1 := by
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  rcases h with ⟨d,l,t,c⟩
  dsimp [raw,threshold,lam,D,C,η] at *
  linarith only [d,t]

theorem ordinary {s v S V : ℝ} (he : patch s v) (hm : patch S V) (h : 2*V≤v) :
    hinge S V=0 := by
  apply max_eq_left
  rcases he with ⟨ed,el,et,ec⟩
  rcases hm with ⟨md,ml,mt,mc⟩
  dsimp [raw,threshold,lam,D,C] at *
  linarith only [et,ec,md,h]

theorem fourth {s v S V : ℝ} (he : extra s v) (hm : patch S V) (wrap : 2*(S-V)<s-v) :
    hinge S V+δ≤hinge s v := by
  rcases he with ⟨ep,above,slant⟩
  rcases hm with ⟨md,ml,mt,mc⟩
  have dpos : (0:ℝ)<δ := by norm_num [δ]
  have pos : 0≤raw s v := dpos.le.trans above.le
  change max 0 (raw S V)+δ≤max 0 (raw s v)
  rw [max_eq_right pos]
  apply (le_sub_iff_add_le).1
  apply max_le
  · linarith only [above]
  · dsimp [raw,threshold,gamma,lam,D,C,δ] at *
    linarith only [slant,wrap,mc]

theorem hinge_midpoint {s v S V t u : ℝ} (hs : s+S=2*t) (hv : v+V=2*u) :
    2*hinge t u≤hinge s v+hinge S V := by
  unfold hinge
  rcases le_total (raw t u) 0 with lo|hi
  · rw [max_eq_left lo]
    linarith only [le_max_left (0:ℝ) (raw s v),le_max_left (0:ℝ) (raw S V)]
  · rw [max_eq_right hi]
    have affine : 2*raw t u=raw s v+raw S V := by
      dsimp [raw,lam]
      linarith only [hs,hv]
    linarith only [affine,le_max_right (0:ℝ) (raw s v),le_max_right (0:ℝ) (raw S V)]

#print axioms range_hinge
#print axioms ordinary
#print axioms fourth
#print axioms hinge_midpoint
end
end FourthJointPatch
