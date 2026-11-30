import DenseIntervalPotential
import Mathlib.Data.Int.Interval

/-! A quadratic height span on a dense interval with arbitrary holes. -/
namespace DenseIntervalSpan
open Finset DenseIntervalPotential

private theorem many_holes (H : Finset ℤ) (x : ℤ) (n : ℕ)
    (hit : ∀ i < n, x-(i+1:ℕ)∈H ∨ x+(i+1:ℕ)∈H) : n ≤ H.card := by
  classical
  let f (i : ℕ) : ℤ := if x-(i+1:ℕ)∈H then x-(i+1:ℕ) else x+(i+1:ℕ)
  have loc (i : ℕ) : f i=x-(i+1:ℕ) ∨ f i=x+(i+1:ℕ) := by
    unfold f
    split <;> tauto
  have inj : Function.Injective f := by
    intro i j eq
    rcases loc i with u|u <;> rcases loc j with v|v <;> rw [u,v] at eq <;> omega
  suffices (range n).card ≤ H.card by simpa using this
  apply card_le_card_of_injOn f _ inj.injOn
  intro i hi
  have hi' : i < n := mem_range.mp hi
  have both := hit i hi'
  unfold f
  split <;> tauto

private theorem potential_change (H : Finset ℤ) (x y : ℤ) :
    |y-x|^2 - 3*(H.card:ℤ)*|y-x| ≤ twicePotential H x y-twicePotential H x x := by
  have lip : (∑ z ∈ H, |y-z|) ≤ (∑ z ∈ H, |x-z|) + (H.card:ℤ)*|y-x| := by
    calc
      _ ≤ ∑ z ∈ H, (|x-z|+|y-x|) := by
        apply sum_le_sum
        intro z _
        simpa only [show x-z+(y-x)=y-z by ring] using abs_add_le (x-z) (y-x)
      _ = _ := by simp [sum_add_distrib]
  unfold twicePotential
  rw [sq_abs]
  nlinarith only [lip]

/-- Among all unit-gain integer heights on a 31/32-full interval, two occupied
points witness a gap of at least the squared interval length divided by 32. -/
theorem dense_interval_span (m : ℤ) (A : Finset ℤ) (h : ℤ → ℤ)
    (hm : 16 ≤ m) (sub : A ⊆ Icc 0 (m-1))
    (dense : 32 * (((Icc 0 (m-1) \ A).card : ℕ) : ℤ) ≤ m)
    (gain : ∀ x ∈ A, ∀ d : ℕ, 0 < d → x-d∈A → x+d∈A →
      1 ≤ h (x-d)+h (x+d)-2*h x) :
    ∃ x ∈ A, ∃ y ∈ A, m^2 ≤ 32*(h y-h x) := by
  classical
  let H := Icc 0 (m-1) \ A
  let k : ℤ := H.card
  change 32*k ≤ m at dense
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let c : ℤ := m/2
  have hc : 2*c ≤ m ∧ m ≤ 2*c+1 := by dsimp [c]; omega
  obtain ⟨x,hx,xc⟩ : ∃ x ∈ A, x ∈ Icc (c-k) c := by
    by_contra! fail
    have incl : Icc (c-k) c ⊆ H := by
      intro x hx
      have xx := mem_Icc.mp hx
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,fun ha => fail x ha hx⟩
    have le := card_le_card incl
    rw [Int.card_Icc] at le
    change _ ≤ H.card at le
    have kk : (H.card:ℤ) = k := rfl
    omega
  have xint := mem_Icc.mp xc
  let f (z : ℤ) := 2*h z-twicePotential H x z
  obtain ⟨a,ha,top⟩ := A.exists_max_image f ⟨x,hx⟩
  let T := A.filter (fun z => f z=f a)
  have ne : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let y := T.max' ne
  have yt : y ∈ T := T.max'_mem ne
  obtain ⟨hy,hyf⟩ := mem_filter.mp yt
  have best (z : ℤ) (hz : z∈A) : f z ≤ f y := hyf ▸ top z hz
  have dead : ¬ ∃ d : ℕ, 0<d ∧ y-d∈A ∧ y+d∈A := by
    intro live
    let d := Nat.find live
    obtain ⟨hd,hl,hr⟩ := Nat.find_spec live
    change 0<d at hd
    change y-d∈A at hl
    change y+d∈A at hr
    have li := mem_Icc.mp (sub hl)
    have ri := mem_Icc.mp (sub hr)
    have hit (j : ℕ) (hj : 0<j) (hjd : j<d) : y-j∈H ∨ y+j∈H := by
      by_cases ha : y-j∈A
      · right
        apply mem_sdiff.mpr
        refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
        intro hb
        exact (Nat.find_min live hjd) ⟨hj,ha,hb⟩
      · exact Or.inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ha⟩)
    have dphi := local_unit_gap (center:=x) hd hit
    have dh := gain y hy d hd hl hr
    have bl := best _ hl
    have br := best _ hr
    have eq : f (y+d) = f y := by
      dsimp only [f] at bl br ⊢
      omega
    have inside : y+d ∈ T := mem_filter.mpr ⟨hr,eq.trans hyf⟩
    have rightmost : y+d ≤ y := T.le_max' _ inside
    omega
  have edge : y ≤ k ∨ m-1-k ≤ y := by
    by_contra! interior
    have le : H.card+1 ≤ H.card := many_holes H y (H.card+1) (by
      intro i hi
      have sz : (i:ℤ)+1 ≤ k+1 := by dsimp [k]; omega
      have pos : (0:ℤ) ≤ i := by positivity
      by_cases l : y-(i+1:ℕ)∈A
      · right
        apply mem_sdiff.mpr
        exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,fun r => dead ⟨i+1,by omega,l,r⟩⟩
      · exact Or.inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,l⟩))
    omega
  let t := |y-x|
  have far : 3*m ≤ 8*t := by
    dsimp [t]
    rcases edge with hl|hr
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  have second : m ≤ 4*(t-3*k) := by omega
  have first : m ≤ 4*t := by omega
  have mul := mul_le_mul first second (by omega : 0≤m) (by omega : 0≤4*t)
  have gap := potential_change H x y
  change t^2-3*k*t ≤ _ at gap
  have bx := best x hx
  dsimp only [f] at bx
  exact ⟨x,hx,y,hy,by nlinarith only [mul,gap,bx]⟩

#print axioms dense_interval_span
end DenseIntervalSpan
