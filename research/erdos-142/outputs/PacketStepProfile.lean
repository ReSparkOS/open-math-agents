import Mathlib.Tactic

/-!
# Exact common differences in the base-19 packet construction

For each balanced digit e in {-1,0,1}, taking a step 19*d+e amounts
to taking a step d among the high digits. A zero low digit gives three
choices for the starting low digit and a nonzero low digit gives one.
-/
namespace PacketStepProfile

def low : Finset ℤ := {0,1,2}
def pack (C D : Finset ℤ) := (C ×ˢ D).image (fun q => 19*q.1+q.2)
def starts (C : Finset ℤ) (d : ℤ) := C.filter (fun x => x+d ∈ C ∧ x+2*d ∈ C)
def count (C : Finset ℤ) (d : ℤ) := (starts C d).card

private theorem small (j : ℤ) : j ∈ low ↔ 0≤j ∧ j≤2 := by
  simp [low]; omega

private theorem divide {C : Finset ℤ} {x : ℤ} (hx : x ∈ pack C low) :
    x/19 ∈ C ∧ x%19 ∈ low := by
  obtain ⟨⟨c,j⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hc,hj⟩ := Finset.mem_product.mp hp
  change c ∈ C at hc
  change j ∈ low at hj
  have bounds := (small j).mp hj
  change (19*c+j)/19∈C ∧ (19*c+j)%19∈low
  have div : (19*c+j)/19=c := by omega
  have mod : (19*c+j)%19=j := by omega
  rw [div,mod]
  exact ⟨hc,hj⟩

private theorem member {C D : Finset ℤ} {c j : ℤ} (hc : c ∈ C) (hj : j ∈ D) :
    19*c+j ∈ pack C D :=
  Finset.mem_image.mpr ⟨(c,j), Finset.mem_product.mpr ⟨hc,hj⟩,rfl⟩

private theorem pack_card (C D : Finset ℤ) (hD : D ⊆ low) :
    (pack C D).card=C.card*D.card := by
  have inj : Set.InjOn (fun q : ℤ×ℤ => 19*q.1+q.2) (C ×ˢ D : Finset _) := by
    rintro ⟨c,j⟩ hp ⟨b,i⟩ hq eqn
    have hjs := (small j).mp (hD (Finset.mem_product.mp hp).2)
    have his := (small i).mp (hD (Finset.mem_product.mp hq).2)
    change 19*c+j=19*b+i at eqn
    exact Prod.ext (by omega) (by omega)
  rw [pack,Finset.card_image_of_injOn inj,Finset.card_product]

/-- A nonempty progression forces its common difference to be 0, 1 or -1
modulo 19. The balanced digit is precisely the change in its low digit. -/
private theorem split_start {C : Finset ℤ} {x h : ℤ} (hx : x ∈ starts (pack C low) h) :
    ∃ d e : ℤ, h=19*d+e ∧ -1≤e ∧ e≤1 ∧
      x/19∈starts C d ∧ x%19∈starts low e := by
  obtain ⟨ha,hb,hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨a0,aj⟩ := divide ha
  obtain ⟨b0,bj⟩ := divide hb
  obtain ⟨c0,cj⟩ := divide hc
  have la := (small _).mp aj
  have lb := (small _).mp bj
  have lc := (small _).mp cj
  let d := (x+h)/19-x/19
  let e := (x+h)%19-x%19
  have rep : h=19*d+e := by dsimp [d,e]; omega
  have lowEq : (x+2*h)%19 = x%19+2*e := by dsimp [e]; omega
  have highEq : (x+2*h)/19 = x/19+2*d := by dsimp [d]; omega
  refine ⟨d,e,rep,by omega,by omega,Finset.mem_filter.mpr ⟨a0,?_,?_⟩,
    Finset.mem_filter.mpr ⟨aj,?_,?_⟩⟩
  · convert b0 using 1; dsimp [d]; ring
  · rwa [← highEq]
  · convert bj using 1; dsimp [e]; ring
  · rwa [← lowEq]

theorem starts_factor (C : Finset ℤ) (d e : ℤ) (lo : -1≤e) (hi : e≤1) :
    starts (pack C low) (19*d+e) = pack (starts C d) (starts low e) := by
  ext x
  constructor
  · intro hx
    obtain ⟨d',e',eqn,lb,ub,hc,hj⟩ := split_start hx
    have dd : d'=d := by omega
    have ee : e'=e := by omega
    subst d'; subst e'
    have back : 19*(x/19)+x%19=x := by omega
    rw [← back]
    exact member hc hj
  · intro hx
    obtain ⟨⟨c,j⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hc,hj⟩ := Finset.mem_product.mp hp
    obtain ⟨a,b,v⟩ := Finset.mem_filter.mp hc
    obtain ⟨l,m,n⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨member a l,?_,?_⟩
    · convert member b m using 1
      ring
    · convert member v n using 1
      ring

theorem profile (C : Finset ℤ) (d e : ℤ) (lo : -1≤e) (hi : e≤1) :
    count (pack C low) (19*d+e)=(if e=0 then 3 else 1)*count C d := by
  unfold count
  rw [starts_factor C d e lo hi,pack_card (starts C d) (starts low e) (Finset.filter_subset _ _)]
  have factor : (starts low e).card = (if e=0 then 3 else 1) := by
    interval_cases e <;> decide
  rw [factor,Nat.mul_comm]

theorem no_other_steps (C : Finset ℤ) (h : ℤ)
    (missing : ∀ d e : ℤ, -1≤e → e≤1 → h≠19*d+e) : count (pack C low) h=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨d,e,eqn,l,u,_⟩ := split_start hx
  exact missing d e l u eqn

#print axioms profile
#print axioms no_other_steps
end PacketStepProfile
