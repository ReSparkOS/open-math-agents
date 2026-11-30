import RidgeGridCeiling
import RidgePoleTradeArea

namespace RidgeContinuumRepair
open MeasureTheory Set RidgeGridCeiling HorizonRidgeParameters
open RefinedRowGeometry (Pt lift ModRow)
open private band volume_band from FlatZeroFloorGap
open private gate_shift from RidgeGridCeiling
noncomputable section
local notation "L" => (11/19:ℝ)
local notation "H" => (7/19:ℝ)
local notation "h₀" => (9/38:ℝ)
local notation "start₀" => (L-1/2-149981/1900000:ℝ)

def oldTop (i : Fin 3) (x : ℝ) : ℝ :=
  min (min 1 ((3-L)/2-x)) (![L+1/2-x,1/2,1] i)
def newTop (x : ℝ) : ℝ :=
  min 1 (2-L-x+min H (max h₀ (h₀+1-x-start₀)))
def topLine (i : Fin 6) (x : ℝ) : ℝ :=
  ![oldTop 0 x,oldTop 1 x,oldTop 2 x,
    (newTop (2*x-1))/2, (newTop (2*x)+1)/2, (newTop (2*x))/2] i
def cover (q : ℕ) : Set Pt :=
  ⋃ i : Fin 6, band 0 1 (fun x => topLine i x-6*trim q) (6*trim q)
def kept (q : ℕ) : Set Pt := {p | limitTile p} \ cover q

theorem cover_area {q : ℕ} (hq : 0<q) :
    volume (cover q) ≤ ENNReal.ofReal (36*trim q) := by
  have eq (i : Fin 6) : volume (band 0 1 (fun x => topLine i x-6*trim q) (6*trim q)) =
      ENNReal.ofReal (6*trim q) := by
    rw [volume_band]
    · simp
    · fin_cases i <;> simp [topLine,oldTop,newTop] <;> fun_prop
    · have := (small hq).1; positivity
  apply (measure_iUnion_fintype_le volume _).trans
  simp_rw [eq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show 36*trim q = 6*(6*trim q) by ring,ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem below {q : ℕ} (p : Pt) (hc : p ∉ cover q) (hx : p.1 ∈ Icc (0:ℝ) 1)
    (i : Fin 6) (hi : p.2≤topLine i p.1) : p.2+6*trim q<topLine i p.1 := by
  by_contra! hn
  apply hc
  apply mem_iUnion.mpr
  refine ⟨i,hx,?_,?_⟩ <;> linarith

private theorem old_kept {q : ℕ} (hq : 0<q) {p : Pt} (hp : old p) (hc : p ∉ cover q) :
    (RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2).P (up (4*trim q) p) := by
  obtain ⟨⟨px,pX,py,pY⟩,pc,hp⟩ := hp
  have bd := below p hc ⟨px.le,pX.le⟩
  have ep := (small hq).1
  rcases hp with a|a|a
  · obtain ⟨x,l,u,z⟩ := a
    have b := bd 0 (by simp [topLine,oldTop]; exact ⟨⟨pY.le,by linarith⟩,by linarith⟩)
    simp [topLine,oldTop] at b
    exact ⟨⟨px,pX,by dsimp [up]; linarith,by dsimp [up]; linarith⟩,
      by dsimp [up,RidgeConvexBarrier.frame]; linarith,Or.inl ⟨x,by dsimp [up,RidgeConvexBarrier.frame]; linarith,
      by dsimp [up,RidgeConvexBarrier.frame]; linarith,by dsimp [up,RidgeConvexBarrier.frame]; linarith⟩⟩
  · obtain ⟨x,y,l⟩ := a
    have b := bd 1 (by simp [topLine,oldTop]; exact ⟨⟨pY.le,by linarith⟩,by norm_num at *; linarith⟩)
    simp [topLine,oldTop] at b
    exact ⟨⟨px,pX,by dsimp [up]; linarith,by dsimp [up]; linarith⟩,
      by dsimp [up,RidgeConvexBarrier.frame]; linarith,Or.inr (Or.inl ⟨x,by dsimp [up,RidgeConvexBarrier.frame]; norm_num at b; linarith,
      by dsimp [up,RidgeConvexBarrier.frame]; linarith⟩)⟩
  · obtain ⟨x,y,l,z⟩ := a
    have b := bd 2 (by simp [topLine,oldTop]; grind)
    simp [topLine,oldTop] at b
    exact ⟨⟨px,pX,by dsimp [up]; linarith,by dsimp [up]; linarith⟩,
      by dsimp [up,RidgeConvexBarrier.frame]; linarith,Or.inr (Or.inr ⟨x,by dsimp [up]; linarith,
      by dsimp [up,RidgeConvexBarrier.frame]; linarith,by dsimp [up,RidgeConvexBarrier.frame]; linarith⟩)⟩

private theorem new_kept {q : ℕ} (hq : 0<q) {w : Pt} (hw : newBase w)
    {i j : ℤ} (tag : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=0))
    (hc : lift w i j ∉ cover q) :
    (RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2).strip (up (8*trim q) w) := by
  obtain ⟨⟨wx,wX,wy,wY⟩,nl,nu,a,side⟩ := hw
  dsimp [baseN] at nl nu side
  have mx : w.1+w.2-(2-L)<max h₀ (h₀+1-w.1-start₀) := by
    rcases side with z|z
    · exact z.trans_le (le_max_left ..)
    · exact (show _ < h₀+1-w.1-start₀ by linarith only [z]).trans_le (le_max_right ..)
  have ceiling : w.2 ≤ newTop w.1 := by
    unfold newTop
    refine le_min wY.le ?_
    rcases le_total H (max h₀ (h₀+1-w.1-start₀)) with le|le
    · rw [min_eq_left le]; linarith
    · rw [min_eq_right le]; linarith
  have b : w.2+12*trim q < newTop w.1 := by
    have get (k : Fin 6) (xx : (lift w i j).1∈Icc (0:ℝ) 1)
        (id : topLine k (lift w i j).1=(newTop w.1+j)/2) : w.2+12*trim q<newTop w.1 := by
      have lo : (lift w i j).2≤topLine k (lift w i j).1 := by rw [id]; dsimp [lift]; linarith only [ceiling]
      have v := below _ hc xx k lo
      rw [id] at v; dsimp [lift] at v; linarith only [v]
    rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply get 3
      · constructor <;> dsimp [lift] <;> push_cast <;> linarith
      · simp [topLine,lift]; congr 1 <;> ring
    · apply get 4
      · constructor <;> dsimp [lift] <;> push_cast <;> linarith
      · simp [topLine,lift]; congr 1 <;> ring
    · apply get 5
      · constructor <;> dsimp [lift] <;> push_cast <;> linarith
      · simp [topLine,lift]; congr 1 <;> ring
  have ep := (small hq).1
  have one := b.trans_le (min_le_left ..)
  have top := b.trans_le (min_le_right ..)
  have ht := min_le_left H (max h₀ (h₀+1-w.1-start₀))
  have mt := min_le_right H (max h₀ (h₀+1-w.1-start₀))
  change w.2+12*trim q<2-L-w.1+min H (max h₀ (h₀+1-w.1-start₀)) at top
  change w.2+12*trim q<1 at one
  dsimp [Data.strip,Data.start,Data.T,Data.n,Data.h,Data.H,Data.V,Data.a,RefinedRowGeometry.a,
    RidgeConvexBarrier.frame,up,RefinedRowGeometry.unitOpen]
  refine ⟨⟨wx,wX,by linarith,by linarith⟩,by linarith,by linarith,a,?_⟩
  rcases le_total h₀ (h₀+1-w.1-start₀) with le|le
  · rw [max_eq_right le] at mt top; right; linarith
  · rw [max_eq_left le] at mt top; left; linarith

theorem inclusion {q : ℕ} (hq : 0<q) {p : Pt} (hp : p∈kept q) :
    let f := RidgeConvexBarrier.frame (trim q) (small hq).1 (small hq).2
    f.tile (RidgePoleTrade.patch f (trim q)) (up (4*trim q) p) := by
  obtain ⟨mem,hc⟩ := hp
  rcases mem with o|⟨w,i,j,hw,tag,rfl⟩
  · exact Or.inl (old_kept hq o hc)
  have tags : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=0) := by tauto
  refine Or.inr ⟨up (8*trim q) w,i,j,⟨new_kept hq hw tags hc,?_⟩,?_⟩
  · rcases tag with o|o|⟨u,v,g⟩
    · exact Or.inl o
    · exact Or.inr (Or.inl o)
    · exact Or.inr (Or.inr ⟨u,v,gate_shift hq hw g⟩)
  · apply Prod.ext <;> dsimp [up,lift] <;> ring

theorem repair (q : ℕ) (hq : 0<q) :
    volume ({p | limitTile p} \ kept q) ≤ ENNReal.ofReal (36*trim q) ∧
    ∃ V : Pt → ℝ, Measurable V ∧
      (∀ p ∈ kept q, 0≤V p ∧ V p ≤ (2:ℝ)^(12*multiplier q+16)) ∧
      (∀ x ∈ kept q, ∀ y ∈ kept q, ∀ z ∈ kept q, ModRow x y z →
        RefinedTileHeight.chord x z ≤ V x+V z-2*V y) := by
  refine ⟨(measure_mono (show {p | limitTile p} \ kept q ⊆ cover q by
    intro p hp; by_contra hn; exact hp.2 ⟨hp.1,hn⟩)).trans (cover_area hq),?_⟩
  let e := trim q
  let f := RidgeConvexBarrier.frame e (small hq).1 (small hq).2
  have enough : 1≤(multiplier q:ℝ)*(f.e+e) := by
    change 1≤((100000000*q:ℕ):ℝ)*(trim q+trim q)
    dsimp [trim]; push_cast; field_simp; linarith
  obtain ⟨_,W,wm,bd,gain⟩ := RidgePoleTrade.admissible f (small hq).1.le
    (by have := (small hq).2; dsimp [e]; linarith : e≤1/16) (multiplier q) enough
  refine ⟨fun p => W (up (4*e) p),wm.comp (by unfold up; fun_prop),?_,?_⟩
  · intro p hp
    have a := bd _ (inclusion hq hp)
    exact ⟨a.1,a.2.trans (gridCap_le q hq)⟩
  intro x hx y hy z hz row
  obtain ⟨k,l,rx,ry⟩ := row
  have r : ModRow (up (4*e) x) (up (4*e) y) (up (4*e) z) :=
    ⟨k,l,rx,by dsimp [up]; linarith only [ry]⟩
  have paid := gain _ _ _ (inclusion hq hx) (inclusion hq hy) (inclusion hq hz) r
  dsimp only [RefinedTileHeight.chord,up] at paid ⊢; linarith only [paid]

#print axioms repair
end
end RidgeContinuumRepair
