import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Stability of local numerical packing under base-19 digit extension

Windows have arbitrary integer origins and positive integer strides. A box
is described by a finite set of direction labels, so repeated step values
are allowed. The threshold is seven sites in the normalized window.
-/
namespace LocalPacketClosure

abbrev F := ZMod 19
private instance : Fact (Nat.Prime 19) := ⟨by decide⟩
def digits : Finset F := {0,1,2}
def extend (C : Set ℤ) : Set ℤ := {x | (x:F) ∈ digits ∧ x/19 ∈ C}

def Fits (C : Set ℤ) (a : ℤ) (s L : ℕ) (I : Finset ℕ) (h : ℕ → ℕ)
    (B : Finset ℕ) : Prop :=
  ∀ b ∈ B, ∀ U ⊆ I, b+U.sum h < L ∧ a+(s:ℤ)*(b+U.sum h : ℕ) ∈ C

def PassesFrom (minLength : ℕ) (C : Set ℤ) : Prop :=
  ∀ (a : ℤ) (s L : ℕ), 0<s → minLength≤L → ∀ (I : Finset ℕ) (h : ℕ → ℕ)
    (B : Finset ℕ), (∀ i ∈ I, 0<h i) → Fits C a s L I h B →
    3^I.card * B.card ≤ L+I.sum h

abbrev Passes := PassesFrom 7

/-- A length-six normalized window detects every genuine three-term
progression, by using the unit step twice. -/
theorem six_detects {C : Set ℤ} (a : ℤ) (s : ℕ) (hs : 0<s) (first : a ∈ C)
    (middle : a+(s:ℤ) ∈ C) (last : a+2*(s:ℤ) ∈ C) : ¬ PassesFrom 6 C := by
  intro claim
  let I := Finset.range 2
  have fit : Fits C a s 6 I (fun _ => 1) {0} := by
    intro b hb U hu
    obtain rfl := Finset.mem_singleton.mp hb
    have count : U.card ≤ 2 := (Finset.card_le_card hu).trans_eq (Finset.card_range _)
    simp only [Finset.sum_const,smul_eq_mul,mul_one,Nat.zero_add]
    refine ⟨by omega,?_⟩
    rcases (show U.card=0 ∨ U.card=1 ∨ U.card=2 by omega) with e|e|e
    · simpa [e] using first
    · simpa [e] using middle
    · simpa [e,mul_comm] using last
  have bound := claim a s 6 hs le_rfl I (fun _ => 1) {0} (fun _ _ => by decide) fit
  norm_num [I] at bound

private theorem cast_ne {x : ℕ} (h : ¬19∣x) : (x:F)≠0 := by
  intro eqn
  apply h
  apply Nat.dvd_of_mod_eq_zero
  have v := congrArg ZMod.val eqn
  simpa [ZMod.val_natCast] using v

set_option maxRecDepth 8000 in
private theorem residue_budget (U : Finset ℕ) (step : ℕ → F)
    (nz : ∀ i ∈ U, step i ≠ 0) (X : Finset F) (hx : X.Nonempty)
    (inside : ∀ x ∈ X, ∀ V ⊆ U, x+V.sum step ∈ digits) : X.card+U.card≤3 := by
  induction U using Finset.induction_on generalizing X with
  | empty =>
    have sub : X ⊆ digits := fun x hx => by simpa using inside x hx ∅ (by rfl)
    exact (by simpa [show digits.card=3 by decide] using Finset.card_le_card sub)
  | @insert i U hi ih =>
    let Y := X ∪ X.image (fun v => v+step i)
    have sub : X ⊆ digits := fun x hx => by simpa using inside x hx ∅ (by simp)
    have growth : X.card < Y.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
      intro same
      have closed (x) (hh : x∈X) : x+step i∈X :=
        same.symm ▸ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hh,rfl⟩) :
          x+step i ∈ Y)
      obtain ⟨x,hx'⟩ := hx
      have test : ∀ x ∈ digits, ∀ y ∈ digits, x ≠ y →
          2*y-x ∈ digits → 3*y-2*x ∉ digits := by decide
      have diff : x≠x+step i := by
        intro eqn
        apply nz i (by simp)
        exact add_left_cancel (show x+step i=x+0 by simpa using eqn.symm)
      exact test x (sub hx') _ (sub (closed x hx')) diff
        (by convert sub (closed _ (closed x hx')) using 1; ring)
        (by convert sub (closed _ (closed _ (closed x hx'))) using 1; ring)
    have inc : U ⊆ insert i U := Finset.subset_insert _ _
    have next := ih (fun v hv => nz v (inc hv)) Y (hx.mono Finset.subset_union_left) (by
      intro x hy V hv
      obtain old|shifted := Finset.mem_union.mp hy
      · exact inside x old V (hv.trans inc)
      · obtain ⟨v,hvX,rfl⟩ := Finset.mem_image.mp shifted
        have all := inside v hvX (insert i V) (Finset.insert_subset_insert _ hv)
        simpa [Finset.sum_insert (fun h => hi (hv h)),add_assoc] using all)
    rw [Finset.card_insert_of_notMem hi]
    omega

-- One inequality covers arbitrary large windows. Only the ranks 0,1,2,3
-- need checking when the window has at most 62 sites.
private theorem numerical {L Q tau t z n j b : ℕ} (hl : 7≤L) (hn : 0<n) (hj : 0<j)
    (width : 19*(n-1)+19*Q+tau<L) (support : j+t≤3)
    (trans : t≤tau) (rank : z≤Q) (cover : b≤j*n)
    (localBound : 3^z*n≤max 7 ((L+18)/19)+Q) :
    3^(t+z)*b≤L+19*Q+tau := by
  let K := 3^t*(3-t)
  have reduce : 3^(t+z)*b ≤ K*(3^z*n) := by
    have bj : b ≤ (3-t)*n := cover.trans (Nat.mul_le_mul_right n (by omega))
    calc
      _ ≤ 3^(t+z)*((3-t)*n) := Nat.mul_le_mul_left _ bj
      _ = _ := by dsimp [K]; rw [pow_add]; ring
  have tt : t≤2 := by omega
  by_cases large : 63≤L
  · have k9 : K≤9 := by dsimp [K]; interval_cases t <;> decide
    have lim : 9*max 7 ((L+18)/19) ≤ L := by omega
    exact reduce.trans ((Nat.mul_le_mul k9 localBound).trans (by omega))
  · have zz : z≤3 := by omega
    apply reduce.trans
    dsimp [K]
    interval_cases t <;> interval_cases z <;> norm_num at * <;> omega

private theorem quotient_sum {I : Finset ℕ} {h : ℕ → ℕ} (divs : ∀ i ∈ I, 19∣h i) :
    I.sum h=19*I.sum (fun i => h i/19) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => by have := divs i hi; omega)

private theorem quotient_eq {a : ℤ} {s x j n : ℕ} (eqn : x=j+19*n) :
    (a+(s:ℤ)*x)/19=(a+(s:ℤ)*j)/19+(s:ℤ)*n := by
  have form : a+(s:ℤ)*x=(a+(s:ℤ)*j)+19*((s:ℤ)*n) := by rw [eqn]; push_cast; ring
  rw [form,Int.add_mul_ediv_left _ _ (by decide : (19:ℤ)≠0)]

private theorem base_rep {b : ℕ} {j : F} (eqn : (b:F)=j) : b=j.val+19*(b/19) := by
  have v := congrArg ZMod.val eqn
  rw [ZMod.val_natCast] at v
  omega

theorem extension_passes {C : Set ℤ} (passes : Passes C) : Passes (extend C) := by
  classical
  intro a s L hs hl I h B positive fit
  by_cases period : 19∣s
  · obtain ⟨v,rfl⟩ := period
    apply passes (a/19) v L (by omega) hl I h B positive
    intro b hb U hu
    obtain ⟨win,mem⟩ := fit b hb U hu
    refine ⟨win,?_⟩
    have high := mem.2
    change (a+((19*v:ℕ):ℤ)*(b+U.sum h:ℕ))/19 ∈ C at high
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at high ⊢
    rw [show a+(19*(v:ℤ))*((b:ℤ)+↑(U.sum h)) =
      a+19*((v:ℤ)*((b:ℤ)+↑(U.sum h))) by ring,
      Int.add_mul_ediv_left _ _ (by decide : (19:ℤ)≠0)] at high
    exact high
  by_cases empty : B = ∅
  · simp [empty]
  have ne := Finset.nonempty_iff_ne_empty.mpr empty
  let H := I.filter (fun i => 19 ∣ h i)
  let T := I \ H
  let q := fun i => h i/19
  let J := B.image (fun b : ℕ => (b:F))
  let gamma := fun j : F => (a:F)+(s:F)*j
  let X := J.image gamma
  let step := fun i => (s:F)*(h i:F)
  have hsub : H ⊆ I := Finset.filter_subset _ _
  have tsub : T ⊆ I := Finset.sdiff_subset
  have divs : ∀ i ∈ H, 19∣h i := fun _ hi => (Finset.mem_filter.mp hi).2
  have nondiv (i) (hi : i∈T) : ¬19∣h i :=
    fun d => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨tsub hi,d⟩)
  have jne : J.Nonempty := ne.image _
  have inject : Function.Injective gamma := by
    intro x y eqn
    exact mul_left_cancel₀ (cast_ne period) (add_left_cancel eqn)
  have cardX : X.card=J.card := Finset.card_image_of_injOn inject.injOn
  have support := residue_budget T step (fun i hi => mul_ne_zero (cast_ne period) (cast_ne (nondiv i hi)))
    X (jne.image _) (by
      intro x hx V hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
      have inc := (fit b hb V (hv.trans tsub)).2.1
      change ((a+(s:ℤ)*(b+V.sum h:ℕ):ℤ):F) ∈ digits at inc
      change (a:F)+(s:F)*(b:F)+V.sum step ∈ digits
      dsimp [step]
      rw [← Finset.mul_sum]
      push_cast at inc
      convert inc using 1
      ring)
  rw [cardX] at support
  let fiber := fun j : F => B.filter (fun v : ℕ => (v:F)=j)
  let quot := fun j : F => (fiber j).image (fun b : ℕ => b/19)
  have equalCard (j) : (quot j).card=(fiber j).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have bx := base_rep (Finset.mem_filter.mp hx).2
    have by' := base_rep (Finset.mem_filter.mp hy).2
    change x/19=y/19 at he
    omega
  obtain ⟨j,hj,biggest⟩ := J.exists_max_image (fun j => (fiber j).card) jne
  obtain ⟨b₀,hb₀,repr⟩ := Finset.mem_image.mp hj
  have fn : (fiber j).Nonempty := ⟨b₀,Finset.mem_filter.mpr ⟨hb₀,repr⟩⟩
  have qn : (quot j).Nonempty := fn.image _
  have cover : B.card ≤ J.card*(quot j).card := by
    rw [equalCard j]
    have all := Finset.card_eq_sum_card_fiberwise
      (s:=B) (t:=J) (f:=fun b : ℕ => (b:F)) (fun b hb => Finset.mem_image.mpr ⟨b,hb,rfl⟩)
    calc
      B.card = ∑ w ∈ J, (fiber w).card := all
      _ ≤ ∑ _w ∈ J, (fiber j).card := Finset.sum_le_sum biggest
      _ = _ := by simp
  have splitSum : I.sum h=19*H.sum q+T.sum h := by
    have sum' := Finset.sum_sdiff (f:=h) hsub
    rw [quotient_sum divs] at sum'
    change T.sum h + 19*H.sum q = I.sum h at sum'
    omega
  have splitCard : I.card=T.card+H.card := (Finset.card_sdiff_add_card_eq_card hsub).symm
  have totalFits : 19*H.sum q+T.sum h<L := by
    have len := (fit b₀ hb₀ I (by rfl)).1
    omega
  have width : 19*((quot j).card-1)+19*H.sum q+T.sum h<L := by
    have incl : quot j ⊆ Finset.range ((L-1-19*H.sum q-T.sum h)/19+1) := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
      have len := (fit b (Finset.mem_filter.mp hb).1 I (by rfl)).1
      apply Finset.mem_range.mpr
      omega
    have count := Finset.card_le_card incl
    rw [Finset.card_range] at count
    omega
  have localBound := passes ((a+(s:ℤ)*j.val)/19) s (max 7 ((L+18)/19))
    hs (le_max_left _ _) H q (quot j) (fun i hi => by
      have d := divs i hi
      have p := positive i (hsub hi)
      dsimp [q]; omega) (by
    intro x hx U hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hbB,eqj⟩ := Finset.mem_filter.mp hb
    obtain ⟨len,mem⟩ := fit b hbB U (hu.trans hsub)
    have rep := base_rep eqj
    have scale : U.sum h=19*U.sum q := quotient_sum (fun i hi => divs i (hu hi))
    have repr' : b+U.sum h=j.val+19*(b/19+U.sum q) := by omega
    refine ⟨?_,?_⟩
    · omega
    · have high := mem.2
      change (a+(s:ℤ)*(b+U.sum h:ℕ))/19 ∈ C at high
      rw [quotient_eq repr'] at high
      exact high)
  have ranks (S : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ i ∈ S, 0<f i) : S.card≤S.sum f := by
    have v := Finset.sum_le_sum (s:=S) (f:=fun _ => 1) (g:=f) (fun i hi => pos i hi)
    simpa using v
  rw [splitSum,splitCard]
  simpa only [Nat.add_assoc] using numerical hl qn.card_pos jne.card_pos width support (ranks T h (fun i hi => positive i (tsub hi)))
    (ranks H q (fun i hi => by have := divs i hi; have := positive i (hsub hi); dsimp [q]; omega))
    cover localBound

private theorem singleton_passes : Passes ({0} : Set ℤ) := by
  intro a s L hs hl I h B positive fit
  by_cases empty : I=∅
  · subst I
    have sub : B ⊆ Finset.range L := by
      intro b hb
      have len := (fit b hb ∅ (by rfl)).1
      simpa using len
    simpa using Finset.card_le_card sub
  · have forced : B=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have p := positive i hi
      have first := (fit b hb ∅ (Finset.empty_subset _)).2
      have last := (fit b hb {i} (Finset.singleton_subset_iff.mpr hi)).2
      simp only [Set.mem_singleton_iff,Finset.sum_empty,Finset.sum_singleton,Nat.add_zero,
        Nat.cast_add] at first last
      have inc : (0:ℤ)< (s:ℤ)*(h i:ℤ) := by positivity
      nlinarith only [first,last,inc]
    simp [forced]

/-- Every finite ternary word cube in base 19 passes all the tests. -/
theorem every_digit_depth (d : ℕ) : Passes (extend^[d] ({0} : Set ℤ)) := by
  induction d with
  | zero => exact singleton_passes
  | succ d ih => simpa only [Function.iterate_succ_apply'] using extension_passes ih

private def seed : Set ℤ := extend {0}
private def smallTrain (p : ℕ) : Set ℤ :=
    {x | ∃ a ∈ Finset.range 3, ∃ b ∈ Finset.range 3, x=(p:ℤ)*a+b}

/-- The seed passes, whereas packetizing it with any multiplier from 2 to
18 fails the test with directions 1,1,p,p. -/
theorem multiplier_sharp : Passes seed ∧ ∀ p, 2≤p → p<19 → ¬ Passes (smallTrain p) := by
  refine ⟨extension_passes singleton_passes,?_⟩
  intro p hp small claim
  let I := Finset.range 4
  let h := fun i : ℕ => if i<2 then 1 else p
  have witness : ∀ n ∈ Finset.Icc (2:ℕ) 18, ∀ U ∈ (Finset.range 4).powerset,
      U.sum (fun i => if i<2 then 1 else n) < 2*n+3 ∧
      ∃ a ∈ Finset.range 3, ∃ b ∈ Finset.range 3,
        ((U.sum (fun i => if i<2 then 1 else n):ℕ):ℤ)=(n:ℤ)*a+b := by decide
  have fit : Fits (smallTrain p) 0 1 (2*p+3) I h {0} := by
    intro b hb U hu
    obtain rfl := Finset.mem_singleton.mp hb
    have both := witness p (Finset.mem_Icc.mpr ⟨hp,by omega⟩) U (Finset.mem_powerset.mpr hu)
    simpa [smallTrain,h] using both
  have test := claim 0 1 (2*p+3) (by decide) (by omega) I h {0}
    (fun i _ => by dsimp [h]; split <;> omega) fit
  simp [I,h,Finset.sum_range_succ] at test
  omega

#print axioms extension_passes
#print axioms every_digit_depth
#print axioms multiplier_sharp
#print axioms six_detects
end LocalPacketClosure
