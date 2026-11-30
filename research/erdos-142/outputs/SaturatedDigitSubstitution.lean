import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic

/-! Replace the common digit alphabet in separated translates contained in
an integer cap. Only containment of the new midpoint discrepancies in the
old ones is required; even a constant image row forces equal centers. -/
namespace SaturatedDigitSubstitution
open scoped Pointwise

def discrepancy (U : Set ℤ) : Set ℤ :=
  {z | ∃ x ∈ U, ∃ y ∈ U, ∃ w ∈ U, z=x+w-2*y}

def separated (T U : Set ℤ) : Prop :=
  ∀ ⦃t⦄, t∈T → ∀ ⦃t'⦄, t'∈T → ∀ ⦃u⦄, u∈U → ∀ ⦃u'⦄, u'∈U →
    t+u=t'+u' → t=t'

theorem equal_centers {T U V A : Set ℤ} (afree : ThreeAPFree A)
    (old : T+U⊆A) (sep : separated T U) (cover : discrepancy V⊆discrepancy U)
    {t₁ t₂ t₃ v₁ v₂ v₃ : ℤ} (h₁ : t₁∈T) (h₂ : t₂∈T) (h₃ : t₃∈T)
    (p₁ : v₁∈V) (p₂ : v₂∈V) (p₃ : v₃∈V)
    (row : (t₁+v₁)+(t₃+v₃)=(t₂+v₂)+(t₂+v₂)) :
    t₁=t₂ ∧ t₂=t₃ := by
  have h : v₁+v₃-2*v₂∈discrepancy V := ⟨v₁,p₁,v₂,p₂,v₃,p₃,rfl⟩
  obtain ⟨u₁,o₁,u₂,o₂,u₃,o₃,eq⟩ := cover h
  have orow : (t₁+u₁)+(t₃+u₃)=(t₂+u₂)+(t₂+u₂) := by omega
  have one : t₁+u₁∈A := old ⟨t₁,h₁,u₁,o₁,rfl⟩
  have two : t₂+u₂∈A := old ⟨t₂,h₂,u₂,o₂,rfl⟩
  have three : t₃+u₃∈A := old ⟨t₃,h₃,u₃,o₃,rfl⟩
  have ab := afree one two three orow
  exact ⟨sep h₁ h₂ o₁ o₂ ab,sep h₂ h₃ o₂ o₃ (by omega)⟩

/-- The translates of the replacement alphabet are disjoint and their union
contains no nonconstant progression. Genuineness of V is used only after
the row of lifted centers has been shown constant. -/
theorem substitute {T U V A : Set ℤ} (afree : ThreeAPFree A)
    (old : T+U⊆A) (sep : separated T U) (cover : discrepancy V⊆discrepancy U)
    (vfree : ThreeAPFree V) :
    ThreeAPFree (T+V) ∧
      Function.Injective (fun p : T × V => (p.1:ℤ)+(p.2:ℤ)) := by
  constructor
  · rintro _ ⟨t₁,h₁,v₁,p₁,rfl⟩ _ ⟨t₂,h₂,v₂,p₂,rfl⟩ _ ⟨t₃,h₃,v₃,p₃,rfl⟩ row
    change (t₁+v₁)+(t₃+v₃)=(t₂+v₂)+(t₂+v₂) at row
    obtain ⟨a,b⟩ := equal_centers afree old sep cover h₁ h₂ h₃ p₁ p₂ p₃ row
    have r : v₁+v₃=v₂+v₂ := by omega
    change t₁+v₁=t₂+v₂
    rw [a,vfree p₁ p₂ p₃ r]
  · rintro ⟨⟨t,h⟩,⟨v,p⟩⟩ ⟨⟨t',h'⟩,⟨v',p'⟩⟩ eq
    change t+v=t'+v' at eq
    obtain ⟨rfl,_⟩ := equal_centers afree old sep cover h h' h' p p' p' (by omega)
    have : v=v' := by omega
    subst v'
    rfl

/-- The binary alphabet in n consecutive ternary places. -/
def cube : ℕ → Finset ℤ
  | 0 => {0}
  | n+1 => cube n ∪ (cube n).image (fun x => x+(3:ℤ)^n)

private theorem lift_bit {n : ℕ} {x b : ℤ} (hx : x∈cube n) (hb : b=0 ∨ b=1) :
    x+b*(3:ℤ)^n∈cube (n+1) := by
  rcases hb with rfl|rfl
  · simp [cube,hx]
  · simp only [one_mul,cube,Finset.mem_union,Finset.mem_image]
    exact Or.inr ⟨x,hx,rfl⟩

private theorem split_level {k z : ℤ} (_hk : 0<k) (lo : -3*k<z) (hi : z<3*k) :
    ∃ a b c : ℤ, (a=0 ∨ a=1) ∧ (b=0 ∨ b=1) ∧ (c=0 ∨ c=1) ∧
      -k<z-(a+c-2*b)*k ∧ z-(a+c-2*b)*k<k := by
  by_cases two : 2*k≤z
  · exact ⟨1,0,1,Or.inr rfl,Or.inl rfl,Or.inr rfl,by omega,by omega⟩
  by_cases one : k≤z
  · exact ⟨1,0,0,Or.inr rfl,Or.inl rfl,Or.inl rfl,by omega,by omega⟩
  by_cases leftmost : z≤-2*k
  · exact ⟨0,1,0,Or.inl rfl,Or.inr rfl,Or.inl rfl,by omega,by omega⟩
  by_cases left : z≤-k
  · exact ⟨1,1,0,Or.inr rfl,Or.inr rfl,Or.inl rfl,by omega,by omega⟩
  exact ⟨0,0,0,Or.inl rfl,Or.inl rfl,Or.inl rfl,by omega,by omega⟩

theorem cube_covers (n : ℕ) (z : ℤ) (lo : -(3:ℤ)^n<z) (hi : z<(3:ℤ)^n) :
    z∈discrepancy (cube n : Set ℤ) := by
  induction n generalizing z with
  | zero =>
    have : z=0 := by simp only [pow_zero] at lo hi; omega
    subst z
    exact ⟨0,by simp [cube],0,by simp [cube],0,by simp [cube],by norm_num⟩
  | succ n ih =>
    rw [pow_succ] at lo hi
    obtain ⟨a,b,c,ha,hb,hc,l,u⟩ := split_level (k:=(3:ℤ)^n) (z:=z) (by positivity)
      (by linarith only [lo]) (by linarith only [hi])
    obtain ⟨x,hx,y,hy,w,hw,eq⟩ := ih _ l u
    refine ⟨x+a*3^n,lift_bit hx ha,y+b*3^n,lift_bit hy hb,w+c*3^n,lift_bit hw hc,?_⟩
    nlinarith only [eq]

def top : ℕ → ℤ
  | 0 => 0
  | n+1 => top n+3^n

theorem top_value (n : ℕ) : 2*top n+1=(3:ℤ)^n := by
  induction n with
  | zero => norm_num [top]
  | succ n ih => rw [top,pow_succ]; linarith only [ih]

theorem cube_top (n : ℕ) : top n∈cube n := by
  induction n with
  | zero => simp [top,cube]
  | succ n ih => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih,rfl⟩)

theorem cube_zero (n : ℕ) : 0∈cube n := by
  induction n with
  | zero => simp [cube]
  | succ n ih => exact Finset.mem_union_left _ ih

theorem cube_bounds {n : ℕ} {x : ℤ} (h : x∈cube n) : 0≤x ∧ x≤top n := by
  induction n generalizing x with
  | zero =>
    have eq : x=0 := by simpa only [cube,Finset.mem_singleton] using h
    simp [eq,top]
  | succ n ih =>
    obtain old|new := Finset.mem_union.mp h
    · obtain ⟨a,b⟩ := ih old
      have pos : 0≤(3:ℤ)^n := by positivity
      exact ⟨a,by rw [top]; omega⟩
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp new
      obtain ⟨a,b⟩ := ih hy
      exact ⟨add_nonneg a (by positivity),by rw [top]; omega⟩

theorem cube_discrepancy (n : ℕ) : discrepancy (cube n : Set ℤ) =
    Set.Ioo (-(3:ℤ)^n) ((3:ℤ)^n) := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,w,hw,rfl⟩
    obtain ⟨a,b⟩ := cube_bounds hx
    obtain ⟨c,d⟩ := cube_bounds hy
    obtain ⟨e,f⟩ := cube_bounds hw
    have eq := top_value n
    constructor <;> omega
  · rintro ⟨lo,hi⟩; exact cube_covers n z lo hi

def scale (d : ℤ) (U : Set ℤ) : Set ℤ := (fun u : ℤ => d*u) '' U

theorem scale_cover (d : ℤ) {U V : Set ℤ} (cover : discrepancy V⊆discrepancy U) :
    discrepancy (scale d V)⊆discrepancy (scale d U) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨p,hp,q,hq,r,hr,eq⟩ := cover (show x+w-2*y∈discrepancy V from ⟨x,hx,y,hy,w,hw,rfl⟩)
  refine ⟨d*p,⟨p,hp,rfl⟩,d*q,⟨q,hq,rfl⟩,d*r,⟨r,hr,rfl⟩,?_⟩
  linear_combination d*eq

theorem scale_free {d : ℤ} (nz : d≠0) {V : Set ℤ} (free : ThreeAPFree V) :
    ThreeAPFree (scale d V) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ row
  have eq : d*(x+z)=d*(y+y) := by simpa only [mul_add] using row
  rw [free hx hy hz (mul_left_cancel₀ nz eq)]

/-- Any cap V in [0,M) fits into the original centers with spacing d, giving
a lower witness of cardinality (#T)(#V) for the same N. -/
theorem ternary_roth {s N M : ℕ} {d : ℤ} (T : Finset ℤ) {A : Set ℤ}
    (dp : 0<d) (size : 2*(M:ℤ)≤(3:ℤ)^s+1) (afree : ThreeAPFree A)
    (box : ∀ z∈A, 0≤z ∧ z<N) (old : (T:Set ℤ)+scale d (cube s : Set ℤ)⊆A)
    (sep : separated (T:Set ℤ) (scale d (cube s : Set ℤ))) :
    T.card*rothNumberNat M≤rothNumberNat N := by
  classical
  obtain ⟨V,within,sizeV,freeV⟩ := rothNumberNat_spec M
  let Z : Set ℤ := (fun x : ℕ => (x:ℤ)) '' (V:Set ℕ)
  have zfree : ThreeAPFree Z := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ row
    change (x:ℤ)+(z:ℤ)=(y:ℤ)+(y:ℤ) at row
    have r : x+z=y+y := by exact_mod_cast row
    rw [freeV hx hy hz r]
  have zbox {z : ℤ} (hz : z∈Z) : 0≤z ∧ z≤top s := by
    obtain ⟨x,hx,rfl⟩ := hz
    have range := Finset.mem_range.mp (within hx)
    have eq := top_value s
    change 0≤(x:ℤ) ∧ (x:ℤ)≤top s
    exact ⟨Int.natCast_nonneg x,by omega⟩
  have cover : discrepancy Z⊆discrepancy (cube s:Set ℤ) := by
    rintro _ ⟨x,hx,y,hy,w,hw,rfl⟩
    obtain ⟨a,b⟩ := zbox hx
    obtain ⟨c,g⟩ := zbox hy
    obtain ⟨e,f⟩ := zbox hw
    have eq := top_value s
    exact cube_covers s _ (by omega) (by omega)
  obtain ⟨legal,unique⟩ := substitute afree old sep (scale_cover d cover) (scale_free dp.ne' zfree)
  let G := ↥T × ↥V
  let addr (p : G) : ℤ := (p.1:ℤ)+d*(p.2:ℕ)
  have mem (p : G) : addr p∈(T:Set ℤ)+scale d Z :=
    ⟨_,p.1.2,_,⟨_,⟨_,p.2.2,rfl⟩,rfl⟩,rfl⟩
  have inj : Function.Injective addr := by
    rintro ⟨t,u⟩ ⟨t',u'⟩ h
    let dw (w : ↥V) : ↥(scale d Z) := ⟨_,⟨_,⟨_,w.2,rfl⟩,rfl⟩⟩
    have he : (t,dw u)=(t',dw u') := unique h
    obtain ⟨e,f⟩ := Prod.mk.inj he
    refine Prod.ext e (Subtype.ext ?_)
    have df : d*(u:ℕ)=d*(u':ℕ) := congrArg Subtype.val f
    exact_mod_cast mul_left_cancel₀ dp.ne' df
  have bound (p : G) : 0≤addr p ∧ addr p<N := by
    have l := (box _ (old ⟨_,p.1.2,_,⟨0,cube_zero s,rfl⟩,rfl⟩)).1
    have h := (box _ (old ⟨_,p.1.2,_,⟨top s,cube_top s,rfl⟩,rfl⟩)).2
    have vz := (zbox (show ((p.2:ℕ):ℤ)∈Z from ⟨_,p.2.2,rfl⟩)).2
    have lo : 0≤(p.1:ℤ) := by simpa only [mul_zero,add_zero] using l
    change (p.1:ℤ)+d*top s<(N:ℤ) at h
    change 0≤(p.1:ℤ)+d*(p.2:ℕ) ∧ (p.1:ℤ)+d*(p.2:ℕ)<(N:ℤ)
    exact ⟨add_nonneg lo (mul_nonneg dp.le (Int.natCast_nonneg _)),
      by linarith only [h,mul_le_mul_of_nonneg_left vz dp.le]⟩
  let f (p : G) := (addr p).toNat
  have fi : Function.Injective f := by
    intro p q h
    apply inj
    change (addr p).toNat=(addr q).toNat at h
    have hp := (bound p).1
    have hq := (bound q).1
    omega
  let E := Finset.univ.image f
  have ec : E.card=T.card*rothNumberNat M := by
    dsimp [E]
    rw [Finset.card_image_of_injective _ fi]
    simp [G,Fintype.card_prod,sizeV]
  apply ThreeAPFree.le_rothNumberNat E _ _ ec
  · rintro _ hx _ hy _ hz row
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
    have cast (v : G) : (f v : ℤ)=addr v := Int.toNat_of_nonneg (bound v).1
    have h := congrArg (fun j : ℕ => (j:ℤ)) row
    change ((f p+f r:ℕ):ℤ)=((f q+f q:ℕ):ℤ) at h
    simp only [Nat.cast_add,cast] at h
    have ab := legal (mem p) (mem q) (mem r) h
    exact congrArg Int.toNat ab
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    have ⟨lo,hi⟩ := bound p
    change (addr p).toNat<N
    omega

#print axioms cube_discrepancy
#print axioms scale_cover
#print axioms ternary_roth
#print axioms substitute
#print axioms cube_covers
end SaturatedDigitSubstitution
