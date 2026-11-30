import SaturatedDigitSubstitution

/-! Decomposition of an integer cap paired in each of several distinct directions. -/
namespace PerfectShiftDecomposition
open scoped Pointwise
open SaturatedDigitSubstitution (cube separated)

def paired (A : Set ℤ) (d : ℤ) : Prop := ∀ x ∈ A, x+d∈A ∨ x-d∈A
def lowerSide (A : Set ℤ) (d : ℤ) : Set ℤ := {x | x∈A ∧ x+d∈A}

private theorem square {A : Set ℤ} (free : ThreeAPFree A) {d u x : ℤ}
    (hne : u≠d) (hd : paired A d) (hu : paired A u)
    (hx : x∈A) (hxd : x+d∈A) (hxu : x+u∈A) : x+u+d∈A := by
  by_contra miss
  have left : x+u-d∈A := (hd _ hxu).resolve_left miss
  have right : x+d-u∈A := (hu _ hxd).resolve_left (by rwa [add_right_comm])
  have h := free left hx right (by ring)
  omega

theorem lower_paired {A : Set ℤ} (free : ThreeAPFree A) {d e : ℤ}
    (dp : 0<d) (ep : 0<e) (ne : d≠e) (pd : paired A d) (pe : paired A e) :
    paired (lowerSide A d) e := by
  intro x hx
  obtain ⟨xmem,dm⟩ := hx
  rcases pe x xmem with plus | minus
  · exact Or.inl ⟨plus,square (u:=e) free (Ne.symm ne) pd pe xmem dm plus⟩
  · have neg : paired A (-e) := by
      intro y hy
      simpa only [←sub_eq_add_neg,sub_neg_eq_add,or_comm] using pe y hy
    have min := square (u:=-e) free (by omega) pd neg xmem dm (by simpa [sub_eq_add_neg] using minus)
    exact Or.inr ⟨minus,by simpa [sub_eq_add_neg] using min⟩

private theorem lower_unique {A : Set ℤ} (free : ThreeAPFree A) {d : ℤ} (dp : 0<d)
    {p q i j : ℤ} (hp : p∈lowerSide A d) (hq : q∈lowerSide A d)
    (bi : i=0 ∨ i=d) (bj : j=0 ∨ j=d) (eqn : p+i=q+j) : p=q := by
  obtain ⟨pp,pd⟩ := hp
  obtain ⟨qq,qd⟩ := hq
  rcases bi with rfl|rfl <;> rcases bj with rfl|rfl
  · omega
  · have h := free qq pp pd (by omega)
    omega
  · have h := free pp qq qd (by omega)
    omega
  · omega

/-- Binary digits at powers of an arbitrary integer radix. -/
def alphabet (r : ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | s+1 => alphabet r s ∪ (alphabet r s).image (fun x => x+r^s)

def bits (r d : ℤ) (s : ℕ) : Set ℤ := (fun x : ℤ => d*x) '' (alphabet r s : Set ℤ)

private theorem bits_succ (r d : ℤ) (s : ℕ) (v : ℤ) :
    v∈bits r d (s+1) ↔ ∃ u∈bits r d s, ∃ b : ℤ, (b=0 ∨ b=d*r^s) ∧ v=u+b := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x∈alphabet r s ∪ (alphabet r s).image (fun x => x+r^s) at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨d*x,⟨x,h,rfl⟩,0,Or.inl rfl,by ring⟩
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact ⟨d*y,⟨y,hy,rfl⟩,_,Or.inr rfl,by ring⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,rfl|rfl,rfl⟩
    · exact ⟨x,Finset.mem_union_left _ hx,by ring⟩
    · exact ⟨x+r^s,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩),by ring⟩

/-- Both directions of the equality are proved, including separation between different
centres. The input concerns only the two possible neighbours at each original site. -/
theorem factor {s : ℕ} {r d : ℤ} (radix : 1<r) (dp : 0<d) {A : Set ℤ} (free : ThreeAPFree A)
    (pairedSteps : ∀ i<s, paired A (d*r^i)) :
    ∃ T : Set ℤ, A=T+bits r d s ∧ separated T (bits r d s) := by
  induction s generalizing A with
  | zero =>
    have h : bits r d 0=({0}:Set ℤ) := by ext u; simp [bits,alphabet]
    refine ⟨A,by rw [h]; ext x; simp,?_⟩
    rw [h]
    intro x _ y _ u hu v hv eqn
    have u0 : u=0 := hu
    have v0 : v=0 := hv
    omega
  | succ s ih =>
    let e := d*r^s
    let B := lowerSide A e
    have ep : 0<e := by dsimp [e]; positivity
    have pe : paired A e := pairedSteps s (by omega)
    have fb : ThreeAPFree B := fun _ hx _ hy _ hz h => free hx.1 hy.1 hz.1 h
    have next : ∀ i<s, paired B (d*r^i) := by
      intro i hi
      have step : d*r^i<e :=
        mul_lt_mul_of_pos_left (pow_lt_pow_right₀ radix hi) dp
      exact lower_paired free ep (by positivity) (by omega) pe (pairedSteps i (by omega))
    obtain ⟨T,tiles,sep⟩ := ih fb next
    have recover {x : ℤ} (hx : x∈B) : ∃ t∈T, ∃ u∈bits r d s, t+u=x := by
      rw [tiles] at hx
      exact hx
    have into {t u : ℤ} (ht : t∈T) (hu : u∈bits r d s) : t+u∈B := by
      rw [tiles]
      exact ⟨t,ht,u,hu,rfl⟩
    refine ⟨T,?_,?_⟩
    · ext x
      constructor
      · intro hx
        rcases pe x hx with plus | minus
        · obtain ⟨t,ht,u,hu,eqn⟩ := recover (x:=x) ⟨hx,plus⟩
          exact ⟨t,ht,u,(bits_succ _ _ _ _).2 ⟨u,hu,0,Or.inl rfl,by ring⟩,eqn⟩
        · obtain ⟨t,ht,u,hu,eqn⟩ := recover (x:=x-e) ⟨minus,by simpa using hx⟩
          exact ⟨t,ht,u+e,(bits_succ _ _ _ _).2 ⟨u,hu,e,Or.inr rfl,rfl⟩,
            by change t+(u+e)=x; omega⟩
      · rintro ⟨t,ht,v,hv,rfl⟩
        obtain ⟨u,hu,b,bi,rfl⟩ := (bits_succ _ _ _ _).1 hv
        have h := into ht hu
        rcases bi with rfl|rfl
        · simpa using h.1
        · simpa only [add_assoc] using h.2
    · intro t ht t' ht' v hv w hw eqn
      obtain ⟨a,ha,i,bi,rfl⟩ := (bits_succ _ _ _ _).1 hv
      obtain ⟨b,hb,j,bj,rfl⟩ := (bits_succ _ _ _ _).1 hw
      have lower := lower_unique free ep (into ht ha) (into ht' hb) bi bj (by linarith only [eqn])
      exact sep ht ht' ha hb lower

#print axioms lower_paired
#print axioms factor

theorem alphabet_three (s : ℕ) : alphabet 3 s = cube s := by
  induction s with
  | zero => rfl
  | succ n ih => simp only [alphabet,cube,ih]

theorem ternary_factor {s : ℕ} {d : ℤ} (dp : 0<d) {A : Set ℤ} (free : ThreeAPFree A)
    (pairedSteps : ∀ i<s, paired A (d*3^i)) :
    ∃ T : Set ℤ, A=T+SaturatedDigitSubstitution.scale d (cube s : Set ℤ) ∧
      separated T (SaturatedDigitSubstitution.scale d (cube s : Set ℤ)) := by
  simpa only [bits,alphabet_three,SaturatedDigitSubstitution.scale] using
    factor (r:=3) (by norm_num) dp free pairedSteps

#print axioms ternary_factor
end PerfectShiftDecomposition

