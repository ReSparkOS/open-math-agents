import ExtremalOverlapGap

/-! A concrete lower bound on the local replacement alphabet and an exclusion
of eight exactly paired ternary shifts at every positive dilation. -/
namespace TernaryEightExtremizer
open ExtremalOverlapGap (overlap paired_of_overlap)

def sites (mask length : ℕ) : Finset ℕ :=
  (Finset.range length).filter (fun x => mask.testBit x)

private theorem increasing_forbidden {mask x y z : ℕ} (xy : x<y) (eqn : x+z=y+y)
    (bx : mask.testBit x=true) (by' : mask.testBit y=true) (bz : mask.testBit z=true)
    (avoid : mask &&& (mask >>> (y-x)) &&& (mask >>> (2*(y-x))) = 0) : False := by
  have read := congrArg (fun v : ℕ => v.testBit x) avoid
  have h₁ : y-x+x=y := by omega
  have h₂ : 2*(y-x)+x=z := by omega
  simp [Nat.testBit_and,Nat.testBit_shiftRight,h₁,h₂,bx,by',bz] at read

theorem free_of_mask {mask length : ℕ}
    (check : ∀ d∈Finset.range length, 0<d →
      mask &&& (mask >>> d) &&& (mask >>> (2*d))=0) :
    ThreeAPFree (sites mask length : Set ℕ) := by
  intro x hx y hy z hz eqn
  obtain ⟨xlo,bx⟩ := Finset.mem_filter.mp hx
  obtain ⟨ylo,by'⟩ := Finset.mem_filter.mp hy
  obtain ⟨zlo,bz⟩ := Finset.mem_filter.mp hz
  simp only [Finset.mem_range] at xlo ylo zlo
  by_contra ne
  rcases lt_or_gt_of_ne ne with xy|yx
  · exact increasing_forbidden xy eqn bx by' bz
      (check (y-x) (Finset.mem_range.mpr (by omega)) (by omega))
  · have zy : z<y := by omega
    exact increasing_forbidden zy (by omega : z+x=y+y) bz by' bx
      (check (y-z) (Finset.mem_range.mpr (by omega)) (by omega))

def witness : ℕ := 0x6180b40043081604000000104000401100400041000000040d02184005a030c000000c301680086102c0800000020800080220080008200000008000000000000000000000000000000000000000000000000000000000000000000000340861001680c300000030c05a0021840b020000000820002008802000208000000206810c2002d01860000006180b40043081604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000008060530000b100982801419008d00004a06010000000000000201814c0002c40260a00506402340001281804000000000000000000000000000000000000000000000000000000000000000201814c0002c40260a0050640234000128180400000000000008060530000b100982801419008d0000ca0601

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem local_card : 262≤rothNumberNat 3281 := by
  apply ThreeAPFree.le_rothNumberNat (sites witness 3281)
  · apply free_of_mask
    decide +kernel
  · exact fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  · decide +kernel

theorem eight_ratio {A : Finset ℤ} {N : ℕ} {d : ℤ} (dp : 0<d)
    (free : ThreeAPFree (A:Set ℤ)) (box : ∀ z∈A, 0≤z ∧ z<N)
    (saturated : ∀ i<8, A.card≤2*overlap A (d*3^i)) :
    262*A.card≤256*rothNumberNat N := by
  have bound := PairedExtremalCount.ternary_bound (s:=8) (M:=3281) dp (by norm_num) free box
    (fun i hi => paired_of_overlap (by positivity) free (saturated i hi))
  calc
    262*A.card = A.card*262 := Nat.mul_comm _ _
    _ ≤ A.card*rothNumberNat 3281 := Nat.mul_le_mul_left _ local_card
    _ ≤ _ := bound

theorem extremum_misses_one {A : Finset ℤ} {N : ℕ} {d : ℤ} (dp : 0<d)
    (free : ThreeAPFree (A:Set ℤ)) (box : ∀ z∈A, 0≤z ∧ z<N)
    (exactSize : A.card=rothNumberNat N) (pos : 0<A.card) :
    ∃ i<8, 2*overlap A (d*3^i)<A.card := by
  by_contra h
  push Not at h
  have loss := eight_ratio dp free box h
  omega

#print axioms free_of_mask
#print axioms local_card
#print axioms eight_ratio
#print axioms extremum_misses_one
end TernaryEightExtremizer

