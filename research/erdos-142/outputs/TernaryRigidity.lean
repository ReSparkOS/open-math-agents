import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Progression-free integer sets that collapse in every ternary cap model

The seven-point seed is progression-free. A map preserving its two-sum
relations into an abelian group of exponent three is constant whenever
its image is progression-free. Glue dilated copies at zero to keep this
property at a fixed positive fraction of the unrestricted optimum.
-/

namespace TernaryRigidity
def seed : Finset ℕ := {0,1,3,8,9,12,14}

theorem seed_free : ThreeAPFree (seed : Set ℕ) := by
  intro x hx y hy z hz eqn
  exact (show ∀ x ∈ seed, ∀ y ∈ seed, ∀ z ∈ seed, x+z=y+y → x=y by decide)
    x hx y hy z hz eqn

def PreservesPairs {G : Type*} [Add G] (A : Finset ℕ) (f : ℕ → G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → f a+f b=f c+f d

def CapImage {G : Type*} [Add G] (A : Finset ℕ) (f : ℕ → G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, f a+f c=f b+f b → f a=f b

theorem seed_constant {G : Type*} [AddCommGroup G] (triple : ∀ z : G, z+z+z=0)
    {f : ℕ → G} (pair : PreservesPairs seed f) (cap : CapImage seed f) :
    ∀ s ∈ seed, f s = f 0 := by
  have h1 := pair 0 (by decide) 9 (by decide) 1 (by decide) 8 (by decide) (by decide)
  have h2 := pair 0 (by decide) 12 (by decide) 3 (by decide) 9 (by decide) (by decide)
  have h3 := pair 3 (by decide) 14 (by decide) 8 (by decide) 9 (by decide) (by decide)
  have h4 := pair 1 (by decide) 14 (by decide) 3 (by decide) 12 (by decide) (by decide)
  have bary : f 1+f 12+f 14=f 9+f 9+f 9 := by
    apply add_left_cancel (a:=f 0+f 3)
    calc
      _ = (f 0+f 12)+(f 3+f 14)+f 1 := by abel
      _ = (f 3+f 9)+(f 8+f 9)+f 1 := by rw [h2,h3]
      _ = (f 1+f 8)+f 3+(f 9+f 9) := by abel
      _ = _ := by rw [← h1]; abel
  have line : f 1+f 12=f 14+f 14 := by
    apply add_right_cancel (b:=f 14)
    rw [bary,triple,triple]
  have a := cap 1 (by decide) 14 (by decide) 12 (by decide) line
  have b : f 12 = f 14 := by rw [a] at line; exact add_left_cancel line
  have c : f 3 = f 14 := by rw [a,b] at h4; exact (add_right_cancel h4).symm
  have d : f 0 = f 9 := by
    rw [b,c,add_comm (f 14) (f 9)] at h2
    exact add_right_cancel h2
  have line2 : f 0+f 8=f 3+f 3 := by
    rw [d,add_comm (f 9) (f 8),← h3,c]
  have e := cap 0 (by decide) 3 (by decide) 8 (by decide) line2
  have g : f 8=f 3 := by rw [e] at line2; exact add_left_cancel line2
  intro s hs
  have cases' : s=0 ∨ s=1 ∨ s=3 ∨ s=8 ∨ s=9 ∨ s=12 ∨ s=14 := by
    simpa [seed] using hs
  rcases cases' with eqn|eqn|eqn|eqn|eqn|eqn|eqn <;> subst s <;> grind

/-- Any affine copy of the seed in the domain is collapsed to one point. -/
theorem affine_constant {G : Type*} [AddCommGroup G] (triple : ∀ z : G, z+z+z=0)
    {A : Finset ℕ} {f : ℕ → G} (pair : PreservesPairs A f) (cap : CapImage A f)
    {offset m : ℕ} (inside : ∀ s ∈ seed, offset+s*m ∈ A) :
    ∀ s ∈ seed, f (offset+s*m)=f offset := by
  let g := fun a => f (offset+a*m)
  have pg : PreservesPairs seed g := by
    intro a ha b hb v hv w hw eqn
    apply pair _ (inside _ ha) _ (inside _ hb) _ (inside _ hv) _ (inside _ hw)
    have mult := congrArg (fun u => u*m) eqn
    change (a+b)*m=(v+w)*m at mult
    linarith only [mult]
  have cg : CapImage seed g := by
    intro a ha b hb v hv eqn
    exact cap _ (inside _ ha) _ (inside _ hb) _ (inside _ hv) eqn
  intro s hs
  simpa [g] using seed_constant triple pg cg s hs

theorem no_injective_cap_model {G : Type*} [AddCommGroup G] (triple : ∀ z : G, z+z+z=0)
    {A : Finset ℕ} {f : ℕ → G} (pair : PreservesPairs A f) (cap : CapImage A f)
    {offset m : ℕ} (hm : 0<m) (inside : ∀ s ∈ seed, offset+s*m ∈ A) :
    ¬ Set.InjOn f (A : Set ℕ) := by
  intro inj
  have inc0 : offset ∈ A := by simpa using inside 0 (by decide)
  have inc1 : offset+m ∈ A := by simpa using inside 1 (by decide)
  have eqn : f (offset+m) = f offset := by
    simpa using affine_constant triple pair cap inside 1 (by decide)
  have same := inj inc1 inc0 eqn
  omega

def glued (L : ℕ) (C : Finset ℕ) :=
  (seed ×ˢ C).image (fun q => q.1*(28*L+q.2))

private theorem member {L : ℕ} {C : Finset ℕ} {s c : ℕ} (hs : s∈seed) (hc : c∈C) :
    s*(28*L+c) ∈ glued L C :=
  Finset.mem_image.mpr ⟨(s,c),Finset.mem_product.mpr ⟨hs,hc⟩,rfl⟩

private theorem small {s : ℕ} (hs : s∈seed) : s≤14 :=
  (show ∀ s ∈ seed, s≤14 by decide) s hs

private theorem low_bound {s c L : ℕ} (hs : s∈seed) (hc : c<L) : s*c<14*L :=
  (Nat.mul_le_mul_right c (small hs)).trans_lt (by omega)

private theorem glued_range {L : ℕ} {C : Finset ℕ} (hc : C ⊆ Finset.range L) :
    glued L C ⊆ Finset.range (406*L) := by
  intro _ hv
  obtain ⟨⟨s,c⟩,hp,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hs,hc'⟩ := Finset.mem_product.mp hp
  change s ∈ seed at hs
  change c ∈ C at hc'
  have high := Nat.mul_le_mul_right (28*L) (small hs)
  have low := low_bound hs (Finset.mem_range.mp (hc hc'))
  apply Finset.mem_range.mpr
  change s*(28*L+c)<406*L
  rw [Nat.mul_add]
  omega

private theorem high_unique {m u v a b : ℕ} (hm : 0<m) (ha : a<m) (hb : b<m)
    (eqn : m*u+a=m*v+b) : u=v := by
  have test := congrArg (fun x => x%m) eqn
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at test
  rw [test] at eqn
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel eqn)

private theorem glued_free {L : ℕ} (hL : 0<L) {C : Finset ℕ} (hc : C ⊆ Finset.range L)
    (freeC : ThreeAPFree (C : Set ℕ)) : ThreeAPFree (glued L C : Set ℕ) := by
  intro x hx y hy z hz eqn
  obtain ⟨⟨s,a⟩,p,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨t,b⟩,q,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨u,c⟩,v,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hs,ha⟩ := Finset.mem_product.mp p
  obtain ⟨ht,hb⟩ := Finset.mem_product.mp q
  obtain ⟨hu,hc'⟩ := Finset.mem_product.mp v
  change s ∈ seed at hs
  change t ∈ seed at ht
  change u ∈ seed at hu
  change a ∈ C at ha
  change b ∈ C at hb
  change c ∈ C at hc'
  have la := low_bound hs (Finset.mem_range.mp (hc ha))
  have lb := low_bound ht (Finset.mem_range.mp (hc hb))
  have lc := low_bound hu (Finset.mem_range.mp (hc hc'))
  change s*(28*L+a)+u*(28*L+c)=t*(28*L+b)+t*(28*L+b) at eqn
  have regroup : (28*L)*(s+u)+(s*a+u*c)=(28*L)*(t+t)+(t*b+t*b) := by linarith only [eqn]
  have high := high_unique (by omega : 0<28*L) (by omega) (by omega) regroup
  have st := seed_free hs ht hu high
  have ut : u=t := by omega
  subst u
  subst s
  change t*(28*L+a)=t*(28*L+b)
  by_cases zero : t=0
  · simp [zero]
  have scaled : t*(a+c)=t*(b+b) := by linarith only [eqn]
  have ab := freeC ha hb hc' (Nat.eq_of_mul_eq_mul_left (by omega) scaled)
  rw [ab]

private theorem glued_size {L : ℕ} (hL : 0<L) {C : Finset ℕ} (hc : C ⊆ Finset.range L) :
    6*C.card ≤ (glued L C).card := by
  let V := seed.erase 0
  let f : ℕ × ℕ → ℕ := fun q => q.1*(28*L+q.2)
  have inj : Set.InjOn f (V ×ˢ C : Finset _) := by
    rintro ⟨s,a⟩ p ⟨t,b⟩ q eqn
    obtain ⟨hs,ha⟩ := Finset.mem_product.mp p
    obtain ⟨ht,hb⟩ := Finset.mem_product.mp q
    change s ∈ V at hs
    change t ∈ V at ht
    change a ∈ C at ha
    change b ∈ C at hb
    have la := low_bound (Finset.mem_of_mem_erase hs) (Finset.mem_range.mp (hc ha))
    have lb := low_bound (Finset.mem_of_mem_erase ht) (Finset.mem_range.mp (hc hb))
    change s*(28*L+a)=t*(28*L+b) at eqn
    have regroup : (28*L)*s+s*a=(28*L)*t+t*b := by linarith only [eqn]
    have st := high_unique (by omega : 0<28*L) (by omega) (by omega) regroup
    subst t
    have pos : 0<s := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hs)
    have ab := Nat.eq_of_mul_eq_mul_left pos eqn
    exact Prod.ext rfl (by omega)
  have sub : (V ×ˢ C).image f ⊆ glued L C := by
    intro _ hv
    obtain ⟨⟨s,c⟩,hp,rfl⟩ := Finset.mem_image.mp hv
    exact member (Finset.mem_of_mem_erase (Finset.mem_product.mp hp).1) (Finset.mem_product.mp hp).2
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_product,show V.card=6 by decide] at count
  exact count

theorem glued_constant {G : Type*} [AddCommGroup G] (triple : ∀ z : G, z+z+z=0)
    {L : ℕ} {C : Finset ℕ} {f : ℕ → G} (pair : PreservesPairs (glued L C) f)
    (cap : CapImage (glued L C) f) : ∀ x ∈ glued L C, f x=f 0 := by
  intro x hx
  obtain ⟨⟨s,c⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hs,hc⟩ := Finset.mem_product.mp hp
  let m := 28*L+c
  have inside (a) (ha : a∈seed) : 0+a*m ∈ glued L C := by simpa [m] using member ha hc
  simpa [m] using affine_constant triple pair cap inside s hs

private theorem subadd (L : ℕ) : ∀ n : ℕ, rothNumberNat (n*L) ≤ n*rothNumberNat L
  | 0 => by simp
  | n+1 => by
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right (subadd L n) _)

theorem rigid_near_maximum (L : ℕ) (hL : 0<L) :
    ∃ A : Finset ℕ, A ⊆ Finset.range (406*L) ∧ ThreeAPFree (A : Set ℕ) ∧
      3*rothNumberNat (406*L) ≤ 203*A.card ∧
      ∀ (G : Type) [AddCommGroup G], (∀ z : G, z+z+z=0) →
      ∀ f : ℕ → G, PreservesPairs A f → CapImage A f → ∀ x ∈ A, f x=f 0 := by
  obtain ⟨C,hc,sz,freeC⟩ := rothNumberNat_spec L
  refine ⟨glued L C,glued_range hc,glued_free hL hc freeC,?_,?_⟩
  · have big := glued_size hL hc
    have maxbound := subadd L 406
    omega
  · intro G inst triple f pair cap
    exact glued_constant triple pair cap

#print axioms rigid_near_maximum
#print axioms no_injective_cap_model
end TernaryRigidity
