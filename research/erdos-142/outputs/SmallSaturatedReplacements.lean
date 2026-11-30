import SaturatedDigitSubstitution

/-! Integer alphabets for exchanging three saturated shifts at radices four
and five. The cardinal bounds hold at every positive integer spacing. -/
namespace SmallSaturatedReplacements
open scoped Pointwise
open SaturatedDigitSubstitution

def cube3 (a b c : ℤ) : Finset ℤ := {0,a,b,a+b,c,a+c,b+c,a+b+c}
def source5 := cube3 1 5 25
def source4 := cube3 1 4 16
def replacement5 : Finset ℤ := {0,1,3,7,8,10,18,21,22,25,27,30,31}
def replacement4 : Finset ℤ := {0,1,5,6,8,13,14,17,19}

private def finiteDiscrepancy (U : Finset ℤ) : Finset ℤ :=
  ((U ×ˢ U) ×ˢ U).image (fun p => p.1.1+p.2-2*p.1.2)

private theorem discrepancy_iff {U : Finset ℤ} {v : ℤ} :
    v∈finiteDiscrepancy U ↔ v∈discrepancy (U:Set ℤ) := by
  constructor
  · intro hv
    obtain ⟨⟨⟨x,y⟩,w⟩,m,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨m,hw⟩ := Finset.mem_product.mp m
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp m
    exact ⟨x,hx,y,hy,w,hw,rfl⟩
  · rintro ⟨x,hx,y,hy,w,hw,rfl⟩
    exact Finset.mem_image.mpr ⟨((x,y),w),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hw⟩,rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem finite_cover (U : Finset ℤ) (lo hi : ℤ)
    (hit : ∀ z∈Finset.Icc lo hi, z∈finiteDiscrepancy U)
    (raw : ∀ x∈U, ∀ y∈U, ∀ w∈U, lo≤x+w-2*y ∧ x+w-2*y≤hi) :
    discrepancy (U:Set ℤ)=Set.Icc lo hi := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,w,hw,rfl⟩
    exact raw x hx y hy w hw
  · intro hz
    exact discrepancy_iff.mp (hit _ (Finset.mem_Icc.mpr hz))

private theorem raw_bounds {U : Finset ℤ} {L : ℤ}
    (bounds : ∀ x∈U, 0≤x ∧ x≤L) :
    ∀ x∈U, ∀ y∈U, ∀ w∈U, -(2*L)≤x+w-2*y ∧ x+w-2*y≤2*L := by
  intro x hx y hy w hw
  obtain ⟨_,_⟩ := bounds x hx
  obtain ⟨_,_⟩ := bounds y hy
  obtain ⟨_,_⟩ := bounds w hw
  constructor <;> omega

private theorem from_box {U V : Finset ℤ} {L : ℤ}
    (span : discrepancy (U:Set ℤ)=Set.Icc (-(2*L)) (2*L))
    (box : ∀x∈V, 0≤x ∧ x≤L) : discrepancy (V:Set ℤ)⊆discrepancy (U:Set ℤ) := by
  rintro _ ⟨x,hx,y,hy,w,hw,rfl⟩
  rw [span]
  exact raw_bounds box x hx y hy w hw

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem five_discrepancy : discrepancy (source5:Set ℤ)=Set.Icc (-62) 62 := by
  apply finite_cover
  · decide +kernel
  · exact raw_bounds (L:=31) (by decide +kernel)

theorem four_discrepancy : discrepancy (source4:Set ℤ)=Set.Icc (-42) 42 := by
  apply finite_cover
  · decide +kernel
  · exact raw_bounds (L:=21) (by decide +kernel)

private theorem free_from_check (V : Finset ℤ)
    (h : ∀ x∈V, ∀ y∈V, ∀ z∈V, x+z=y+y → x=y) : ThreeAPFree (V:Set ℤ) := by
  intro x hx y hy z hz row
  exact h x hx y hy z hz row

theorem five_free : ThreeAPFree (replacement5:Set ℤ) := free_from_check _ (by decide +kernel)
theorem four_free : ThreeAPFree (replacement4:Set ℤ) := free_from_check _ (by decide +kernel)

theorem alphabet_sizes : source5.card=8 ∧ replacement5.card=13 ∧
    source4.card=8 ∧ replacement4.card=9 := by decide +kernel

/-- Cardinality of any admissible separated replacement inside the same interval. -/
theorem replace_roth {N : ℕ} {d L : ℤ} (T U V : Finset ℤ) {A : Set ℤ}
    (dp : 0<d) (zero : 0∈U) (top : L∈U) (boundV : ∀v∈V, 0≤v ∧ v≤L)
    (cover : discrepancy (V:Set ℤ)⊆discrepancy (U:Set ℤ)) (vfree : ThreeAPFree (V:Set ℤ))
    (afree : ThreeAPFree A) (box : ∀ z∈A, 0≤z ∧ z<N)
    (old : (T:Set ℤ)+scale d (U:Set ℤ)⊆A) (sep : separated (T:Set ℤ) (scale d (U:Set ℤ))) :
    T.card*V.card≤rothNumberNat N := by
  classical
  obtain ⟨legal,unique⟩ := substitute afree old sep (scale_cover d cover) (scale_free dp.ne' vfree)
  let G := ↥T × ↥V
  let addr (p : G) : ℤ := (p.1:ℤ)+d*(p.2:ℤ)
  have mem (p : G) : addr p∈(T:Set ℤ)+scale d (V:Set ℤ) :=
    ⟨_,p.1.2,_,⟨_,p.2.2,rfl⟩,rfl⟩
  have inj : Function.Injective addr := by
    rintro ⟨t,u⟩ ⟨t',u'⟩ h
    let dw (w : ↥V) : ↥(scale d (V:Set ℤ)) := ⟨_,⟨_,w.2,rfl⟩⟩
    have he : (t,dw u)=(t',dw u') := unique h
    obtain ⟨e,f⟩ := Prod.mk.inj he
    refine Prod.ext e (Subtype.ext ?_)
    have df : d*(u:ℤ)=d*(u':ℤ) := congrArg Subtype.val f
    exact mul_left_cancel₀ dp.ne' df
  have bound (p : G) : 0≤addr p ∧ addr p<N := by
    have l := (box _ (old ⟨_,p.1.2,_,⟨0,zero,rfl⟩,rfl⟩)).1
    have h := (box _ (old ⟨_,p.1.2,_,⟨L,top,rfl⟩,rfl⟩)).2
    obtain ⟨vlo,vhi⟩ := boundV _ p.2.2
    have lo : 0≤(p.1:ℤ) := by simpa only [mul_zero,add_zero] using l
    change (p.1:ℤ)+d*L<(N:ℤ) at h
    exact ⟨add_nonneg lo (mul_nonneg dp.le vlo),
      by change (p.1:ℤ)+d*(p.2:ℤ)<(N:ℤ)
         linarith only [h,mul_le_mul_of_nonneg_left vhi dp.le]⟩
  let f (p : G) := (addr p).toNat
  have fi : Function.Injective f := by
    intro p q h
    apply inj
    change (addr p).toNat=(addr q).toNat at h
    have hp := (bound p).1
    have hq := (bound q).1
    omega
  let E := Finset.univ.image f
  have ec : E.card=T.card*V.card := by
    dsimp [E]
    rw [Finset.card_image_of_injective _ fi]
    simp [G,Fintype.card_prod]
  apply ThreeAPFree.le_rothNumberNat E _ _ ec
  · rintro _ hx _ hy _ hz row
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
    have cast (v : G) : (f v : ℤ)=addr v := Int.toNat_of_nonneg (bound v).1
    have h := congrArg (fun j : ℕ => (j:ℤ)) row
    change ((f p+f r:ℕ):ℤ)=((f q+f q:ℕ):ℤ) at h
    simp only [Nat.cast_add,cast] at h
    exact congrArg Int.toNat (legal (mem p) (mem q) (mem r) h)
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    have ⟨lo,hi⟩ := bound p
    change (addr p).toNat<N
    omega

theorem five_roth {N : ℕ} {d : ℤ} (T : Finset ℤ) {A : Set ℤ}
    (dp : 0<d) (afree : ThreeAPFree A) (box : ∀ z∈A, 0≤z ∧ z<N)
    (old : (T:Set ℤ)+scale d (source5:Set ℤ)⊆A)
    (sep : separated (T:Set ℤ) (scale d (source5:Set ℤ))) :
    T.card*13≤rothNumberNat N := by
  have hb : ∀ v∈replacement5, 0≤v ∧ v≤31 := by decide +kernel
  simpa only [alphabet_sizes.2.1] using replace_roth T source5 replacement5 dp
    (by decide +kernel) (by decide +kernel) hb (from_box five_discrepancy hb) five_free afree box old sep

theorem four_roth {N : ℕ} {d : ℤ} (T : Finset ℤ) {A : Set ℤ}
    (dp : 0<d) (afree : ThreeAPFree A) (box : ∀ z∈A, 0≤z ∧ z<N)
    (old : (T:Set ℤ)+scale d (source4:Set ℤ)⊆A)
    (sep : separated (T:Set ℤ) (scale d (source4:Set ℤ))) :
    T.card*9≤rothNumberNat N := by
  have hb : ∀ v∈replacement4, 0≤v ∧ v≤21 := by decide +kernel
  simpa only [alphabet_sizes.2.2.2] using replace_roth T source4 replacement4 dp
    (by decide +kernel) (by decide +kernel) hb (from_box four_discrepancy hb) four_free afree box old sep

#print axioms five_discrepancy
#print axioms four_discrepancy
#print axioms five_free
#print axioms four_free
#print axioms alphabet_sizes
#print axioms five_roth
#print axioms four_roth
end SmallSaturatedReplacements
