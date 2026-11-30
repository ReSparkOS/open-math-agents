import SaturatedDigitSubstitution

/-! A general finite alphabet replacement gives a witness for the genuine
integer Roth number, with an arbitrary original alphabet and dilation. -/
namespace UniversalDigitCard
open scoped Pointwise
open SaturatedDigitSubstitution (discrepancy scale separated substitute scale_cover scale_free)

/-- If both ends of the replacement interval are present in U, each new
translate automatically stays in the same ambient N-interval. -/
theorem generic_replacement_card {N : ℕ} {d H : ℤ} (T U V : Finset ℤ) {A : Set ℤ}
    (dp : 0<d) (ends : 0∈U ∧ H∈U) (vbox : ∀ v∈V, 0≤v ∧ v≤H)
    (vfree : ThreeAPFree (V:Set ℤ)) (cover : discrepancy (V:Set ℤ)⊆discrepancy (U:Set ℤ))
    (afree : ThreeAPFree A) (box : ∀ z∈A, 0≤z ∧ z<N)
    (old : (T:Set ℤ)+scale d (U:Set ℤ)⊆A)
    (sep : separated (T:Set ℤ) (scale d (U:Set ℤ))) :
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
    have l := (box _ (old ⟨_,p.1.2,_,⟨0,ends.1,rfl⟩,rfl⟩)).1
    have h := (box _ (old ⟨_,p.1.2,_,⟨H,ends.2,rfl⟩,rfl⟩)).2
    obtain ⟨vz,vh⟩ := vbox p.2 p.2.2
    have lo : 0≤(p.1:ℤ) := by simpa only [mul_zero,add_zero] using l
    change (p.1:ℤ)+d*H<(N:ℤ) at h
    change 0≤(p.1:ℤ)+d*(p.2:ℤ) ∧ (p.1:ℤ)+d*(p.2:ℤ)<(N:ℤ)
    exact ⟨add_nonneg lo (mul_nonneg dp.le vz),
      by linarith only [h,mul_le_mul_of_nonneg_left vh dp.le]⟩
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
    have ab := legal (mem p) (mem q) (mem r) h
    exact congrArg Int.toNat ab
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    have ⟨lo,hi⟩ := bound p
    change (addr p).toNat<N
    omega
#print axioms generic_replacement_card
end UniversalDigitCard
