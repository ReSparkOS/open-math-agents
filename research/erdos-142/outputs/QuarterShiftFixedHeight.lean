import QuarterShiftOddObstruction
import CriticalCutRank

/-! Even adding a single odd lift is impossible when the original odd-sheet
perspective height is held fixed. For arbitrary replacement heights the
necessary consequence is a drop of 3/16 between two original base sites. -/
namespace QuarterShiftFixedHeight
open VariableCutGeometry (Pt ModRow unitOpen lift a n strip lowGuard)
open RefinedTileHeight (chord energy)
open QuarterShiftOddObstruction (partner extension)

noncomputable section

def middle (w : Pt) : Pt := (w.1+1/4,w.2-1/4)

theorem middle_n (w : Pt) : n (middle w)=n w := by unfold n middle; dsimp; ring
theorem middle_a (w : Pt) : a (middle w)=a w-1/4 := by
  unfold a RefinedRowGeometry.a middle; dsimp; ring

theorem middle_in_strip {η : ℝ} {w : Pt} (hη : 0≤η) (he : extension η w) :
    strip η (middle w) := by
  obtain ⟨⟨x,X,y,Y⟩,en,eN,ext,_,guard⟩ := he
  have ext' : w.1<1/2 := by unfold a RefinedRowGeometry.a at ext; linarith
  have positive : 0<n w := hη.trans_lt en
  have eq : n w = w.1+w.2-111/80 := rfl
  have low : n w<173/560 := by linarith only [eq,ext',Y]
  have hu : unitOpen (middle w) := by
    unfold unitOpen RefinedRowGeometry.unitOpen middle
    exact ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩
  have ac : a w<3/4 := by unfold a RefinedRowGeometry.a; linarith only [eq,positive,Y]
  have increase : (49/80-a w)*(107/560+2*n w) ≤
      (49/80-(a w-1/4))*(107/560+2*n w) := by nlinarith only [positive]
  refine ⟨hu,by rwa [middle_n],by rwa [middle_n],by rw [middle_a]; linarith only [ac],
    Or.inl (by rwa [middle_n]),?_⟩
  unfold lowGuard at guard ⊢
  rw [middle_n,middle_a]
  rcases guard with h | h | ⟨h₁,h₂⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.trans_le increase))
  · exact Or.inr (Or.inr ⟨h₁,h₂.trans_le increase⟩)

def Odd (i j : ℤ) : Prop := (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)

theorem ordinary (w : Pt) (i j : ℤ) :
    ModRow (lift (partner w) i j) (lift (middle w) i j) (lift w i j) :=
  ⟨0,0,by simp only [lift,RefinedRowGeometry.lift,partner,middle,Int.cast_zero]; ring,
    by simp only [lift,RefinedRowGeometry.lift,partner,middle,Int.cast_zero]; ring⟩

theorem small_chord (w : Pt) (i j : ℤ) :
    chord (lift (partner w) i j) (lift w i j)=1/8 := by
  unfold chord lift RefinedRowGeometry.lift partner
  dsimp; ring

/-- If either extension tag is added, the original odd-sheet heights must
drop by at least 3/16. The two original lifts at the partner share a height
whenever repeated-endpoint midpoint inequalities hold. -/
theorem necessary_drop (w : Pt) {S : Pt→Prop} {height : Pt→ℝ} {i j : ℤ}
    (odd : Odd i j) (ext : S (lift w i j))
    (b₁ : S (lift (partner w) 1 0)) (b₂ : S (lift (partner w) 0 1))
    (mid : S (lift (middle w) i j))
    (gain : ∀ x y z, S x → S y → S z → ModRow x y z →
      chord x z ≤ height x+height z-2*height y) :
    height (lift (middle w) i j) ≤ height (lift (partner w) i j)-3/16 := by
  have tie (q : Pt) (one : S (lift q 1 0)) (two : S (lift q 0 1)) :
      height (lift q 1 0)=height (lift q 0 1) := by
    have r₁ : ModRow (lift q 1 0) (lift q 0 1) (lift q 1 0) :=
      ⟨1,-1,by simp [lift,RefinedRowGeometry.lift]; ring,by simp [lift,RefinedRowGeometry.lift]; ring⟩
    have r₂ : ModRow (lift q 0 1) (lift q 1 0) (lift q 0 1) :=
      ⟨-1,1,by simp [lift,RefinedRowGeometry.lift]; ring,by simp [lift,RefinedRowGeometry.lift]; ring⟩
    have g₁ := gain _ _ _ one two one r₁
    have g₂ := gain _ _ _ two one two r₂
    simp only [chord,sub_self,zero_pow (by decide : 2≠0),add_zero] at g₁ g₂
    linarith only [g₁,g₂]
  have eq := tie _ b₁ b₂
  obtain ⟨_,_,r₁,r₂⟩ := QuarterShiftOddObstruction.four_rows w
  rcases odd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := gain _ _ _ b₁ ext b₂ r₁
    have g := gain _ _ _ b₁ mid ext (ordinary w 1 0)
    rw [QuarterShiftOddObstruction.odd_chord] at h
    rw [small_chord] at g
    linarith only [eq,h,g]
  · have h := gain _ _ _ b₁ ext b₂ r₂
    have g := gain _ _ _ b₂ mid ext (ordinary w 0 1)
    rw [QuarterShiftOddObstruction.odd_chord] at h
    rw [small_chord] at g
    linarith only [eq,h,g]

theorem perspective_mono {k : ℕ} (hk : 1≤k) {C y a₁ a₂ : ℝ} (y0 : 0≤y)
    (inc : a₁≤a₂) (right : a₂<C) :
    CriticalCutRank.rank k C y a₁ ≤ CriticalCutRank.rank k C y a₂ := by
  cases k with
  | zero => omega
  | succ k =>
    have d₂ : 0<C-a₂ := sub_pos.mpr right
    have d₁ : 0<C-a₁ := sub_pos.mpr (inc.trans_lt right)
    have frac : y/(C-a₁)≤y/(C-a₂) := by
      apply (div_le_div_iff₀ d₁ d₂).2
      nlinarith only [mul_nonneg y0 (sub_nonneg.mpr inc)]
    have cancel (d : ℝ) (hd : 0<d) : d*(y/d)^(k+1)=y*(y/d)^k := by
      rw [pow_succ]
      calc d*((y/d)^k*(y/d)) = (y/d*d)*(y/d)^k := by ring
           _ = y*(y/d)^k := by rw [div_mul_cancel₀ _ hd.ne']
    unfold CriticalCutRank.rank
    rw [cancel _ d₁,cancel _ d₂]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg y0 d₁.le) frac k) y0

theorem energy_drop_lt (w : Pt) (h : unitOpen (partner w)) :
    energy (partner w)-3/16 < energy (middle w) := by
  have W₁ := h.2.1
  have W₂ := h.2.2.1
  unfold partner at W₁ W₂
  unfold energy partner middle
  dsimp at W₁ W₂ ⊢
  nlinarith only [W₁,W₂]

def fixed (k : ℕ) (C V W : ℝ) (w : Pt) : ℝ :=
  V+W*CriticalCutRank.rank k C (n w) (a w)+energy w

theorem no_single_extension {η C V W : ℝ} {k : ℕ} (hη : 0≤η) (hk : 1≤k)
    (cn : 1/2≤C) (wn : 0≤W) (S : Pt→Prop) (height : Pt→ℝ)
    (gain : ∀ x y z, S x → S y → S z → ModRow x y z →
      chord x z ≤ height x+height z-2*height y)
    (original : ∀ q, strip η q → ∀ i j, Odd i j →
      S (lift q i j) ∧ height (lift q i j)=fixed k C V W q)
    {w : Pt} (he : extension η w) {i j : ℤ} (odd : Odd i j) : ¬S (lift w i j) := by
  intro ext
  have hb := QuarterShiftOddObstruction.partner_in_strip hη he
  have hm := middle_in_strip hη he
  have drop := necessary_drop w odd ext (original _ hb 1 0 (Or.inl ⟨rfl,rfl⟩)).1
    (original _ hb 0 1 (Or.inr ⟨rfl,rfl⟩)).1 (original _ hm i j odd).1 gain
  rw [(original _ hm i j odd).2,(original _ hb i j odd).2] at drop
  have y0 : 0≤n w := hη.trans he.2.1.le
  have d : a (partner w)≤a (middle w) := by
    rw [QuarterShiftOddObstruction.partner_a,middle_a]; linarith
  have r := perspective_mono hk y0 d (hm.2.2.2.1.trans_le cn)
  have en := energy_drop_lt w hb.1
  unfold fixed at drop
  rw [QuarterShiftOddObstruction.partner_n,middle_n] at drop
  linarith only [drop,en,mul_le_mul_of_nonneg_left r wn]

#print axioms necessary_drop
#print axioms perspective_mono
#print axioms energy_drop_lt
#print axioms no_single_extension
end
end QuarterShiftFixedHeight
