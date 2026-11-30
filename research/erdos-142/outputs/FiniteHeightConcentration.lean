import FiniteHeightProduct

/-! The elementary second-moment estimate for weights on finite product
alphabets, with counting measure throughout. -/
namespace FiniteHeightConcentration
noncomputable section
variable {B : Type*} [Fintype B]

def total (v : B→ℝ) {k : ℕ} (x : Fin k → B) : ℝ := ∑ i, v (x i)

theorem second_moment {v : B→ℝ} {V : ℝ} (center : ∑ b, v b=0)
    (bound : ∑ b, (v b)^2≤Fintype.card B*V) (k : ℕ) :
    ∑ x : Fin k → B, (total v x)^2≤(Fintype.card B:ℝ)^k*k*V := by
  classical
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have shift (s : ℝ) : ∑ b, (v b+s)^2 = (∑ b, (v b)^2)+Fintype.card B*s^2 := by
      simp_rw [show ∀ b, (v b+s)^2 = (v b)^2 + (2*s)*v b + s^2 by intro b; ring]
      simp [Finset.sum_add_distrib,←Finset.mul_sum,center]
    have decomp : ∑ x : Fin (k+1) → B, (total v x)^2 =
        ∑ t : Fin k → B, ∑ b : B, (v b+total v t)^2 := by
      rw [←(Fin.consEquiv (fun _ : Fin (k+1) => B)).sum_comp (fun x => (total v x)^2),
        Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro b _
      simp [total,Fin.sum_univ_succ]
    simp_rw [decomp,shift,Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_succ]
    rw [pow_succ (Fintype.card B:ℝ) k]
    have left := mul_le_mul_of_nonneg_left bound (show 0≤(Fintype.card B:ℝ)^k by positivity)
    have right := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (Fintype.card B) : 0≤(Fintype.card B:ℝ))
    linarith only [left,right]

def countWeight (w : B→ℕ) {k : ℕ} (x : Fin k→B) : ℕ := ∑ i, w (x i)

/-- At least three quarters of all words have weights among at most
2Ur+1 consecutive integers, for every positive integer r with k≤r². -/
theorem central_band [Nonempty B] (w : B→ℕ) (U : ℕ) (positive : 0<U)
    (cap : ∀ b, w b≤U) (k r : ℕ) (rp : 0<r) (radius : k≤r^2) :
    ∃ T : Finset ℕ, T.Nonempty ∧ T.card≤2*(U*r)+1 ∧
      3*(Fintype.card B)^k≤4*(Finset.univ.filter (fun x : Fin k→B => countWeight w x∈T)).card := by
  classical
  let c : ℝ := Fintype.card B
  have cp : 0<c := Nat.cast_pos.mpr Fintype.card_pos
  let M := (∑ b, (w b:ℝ))/c
  let v := fun b => (w b:ℝ)-M
  have mean : (∑ b, (w b:ℝ))=c*M := by dsimp [M]; field_simp
  have m0 : 0≤M := div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) cp.le
  have centered : ∑ b, v b=0 := by simp [v,Finset.sum_sub_distrib,mean,c]
  have var : ∑ b, (v b)^2≤(Fintype.card B:ℝ)*((U:ℝ)^2/4) := by
    have point (b : B) : (v b)^2 ≤ (U-2*M)*(w b)+M^2 := by
      dsimp [v]
      have wb : (w b:ℝ)≤U := by exact_mod_cast cap b
      nlinarith only [mul_nonneg (Nat.cast_nonneg (w b) : 0≤(w b:ℝ)) (sub_nonneg.mpr wb)]
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => point b)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,mean] at s
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s
    change ∑ b, (v b)^2≤c*((U:ℝ)^2/4)
    change ∑ b, (v b)^2≤(U-2*M)*(c*M)+c*M^2 at s
    nlinarith only [s,mul_nonneg cp.le (sq_nonneg (M-(U:ℝ)/2))]
  have moment := second_moment centered var k
  let m := ⌊(k:ℝ)*M⌋₊
  let R := U*r
  let T := Finset.Icc (m-R) (m+R)
  let bad := Finset.univ.filter (fun x : Fin k→B => countWeight w x∉T)
  have Rpos : 0<(R:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos positive rp)
  have mlo : (m:ℝ)≤k*M := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) m0)
  have mhi : (k:ℝ)*M<m+1 := Nat.lt_floor_add_one _
  have centr (x : Fin k→B) : total v x=(countWeight w x:ℝ)-k*M := by
    simp [total,v,countWeight,Finset.sum_sub_distrib]
  have bad_large (x : Fin k→B) (hx : x∈bad) : (R:ℝ)^2≤(total v x)^2 := by
    rw [centr]
    have outside := (Finset.mem_filter.mp hx).2
    by_cases h : countWeight w x<m-R
    · have low : countWeight w x+R≤m := by omega
      have ll : (countWeight w x:ℝ)+R≤m := by exact_mod_cast low
      have le : (R:ℝ)≤(k:ℝ)*M-countWeight w x := by linarith
      nlinarith only [sq_le_sq' (by linarith : -((k:ℝ)*M-countWeight w x)≤R) le]
    · have out : m+R<countWeight w x := by
        by_contra! hi
        exact outside (Finset.mem_Icc.mpr ⟨by omega,hi⟩)
      have hi : (m:ℝ)+R+1≤countWeight w x := by exact_mod_cast out
      have le : (R:ℝ)≤(countWeight w x:ℝ)-k*M := by linarith
      exact sq_le_sq' (by linarith) le
  have bad_bound := Finset.sum_le_sum (s:=bad) (fun x hx => bad_large x hx)
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (s:=bad) (t:=Finset.univ)
    (Finset.subset_univ bad) (fun x _ _ => sq_nonneg (total v x))
  have mass := (bad_bound.trans sub).trans moment
  simp only [Finset.sum_const,nsmul_eq_mul] at mass
  have variance_cost : (k:ℝ)*((U:ℝ)^2/4)≤(R:ℝ)^2/4 := by
    have kr : (k:ℝ)≤(r:ℝ)^2 := by exact_mod_cast radius
    dsimp [R]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right kr (sq_nonneg (U:ℝ))]
  have mn := mul_le_mul_of_nonneg_left variance_cost (show 0≤c^k by positivity)
  have raw : (bad.card:ℝ)*(R:ℝ)^2≤c^k*(R:ℝ)^2/4 := by
    change (bad.card:ℝ)*(R:ℝ)^2≤c^k*k*((U:ℝ)^2/4) at mass
    linarith only [mass,mn]
  have count : (4:ℝ)*bad.card≤c^k := by
    apply le_of_mul_le_mul_right (a:=((R:ℝ)^2)) _ (sq_pos_of_pos Rpos)
    linarith only [raw]
  dsimp only [c] at count
  have bc : 4*bad.card≤(Fintype.card B)^k := by exact_mod_cast count
  let good := Finset.univ.filter (fun x : Fin k→B => countWeight w x∈T)
  have partition : good.card+bad.card=(Fintype.card B)^k := by
    simpa only [good,bad,Finset.card_univ,Fintype.card_fun,Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun x : Fin k→B => countWeight w x∈T))
  refine ⟨T,⟨m,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_,?_⟩
  · simp only [T,Nat.card_Icc]
    change m+R+1-(m-R)≤2*R+1
    omega
  · change 3*(Fintype.card B)^k≤4*good.card
    omega

#print axioms second_moment
#print axioms central_band

open FiniteHeightProduct

/-- Dimension-explicit square-root denominator. This is a statement about
an actual level of actual group-valued words and ordinary additive rows. -/
theorem exists_cap {G : Type*} [AddCommGroup G] (D : Finset G) (w : G→ℕ) (U : ℕ)
    (cap : ∀x∈D, w x≤U) (double : Function.Injective (fun x : G => x+x))
    (gain : ∀ x∈D, ∀ y∈D, ∀ z∈D, x+z=y+y → x≠z → 2*w y<w x+w z)
    (k r : ℕ) (rp : 0<r) (radius : k≤r^2) :
    ∃ s : ℕ, ThreeAPFree (level D w k s:Set (Fin k → G)) ∧
      3*D.card^k≤4*(2*(U*r)+1)*(level D w k s).card := by
  classical
  by_cases positive : 0<U
  · by_cases inhabited : D.Nonempty
    · let _ : Nonempty ↥D := inhabited.to_subtype
      let code (x : Fin k→↥D) (i : Fin k) : G := x i
      have inject : Function.Injective code := by
        intro a b h
        funext i
        exact Subtype.ext (congrFun h i)
      let u (b : ↥D) := w b
      obtain ⟨T,tn,ts,conc⟩ := central_band u U positive (fun b => cap b b.2) k r rp radius
      let good := Finset.univ.filter (fun x : Fin k→↥D => countWeight u x∈T)
      have inT : (good:Set (Fin k→↥D)).MapsTo (countWeight u) T :=
        fun _ h => (Finset.mem_filter.mp h).2
      have bound (j : ℕ) : (good.filter (fun x => countWeight u x=j)).card≤(level D w k j).card := by
        let F := good.filter (fun x => countWeight u x=j)
        have sub : F.image code⊆level D w k j := by
          intro x hx
          obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (b i).2),(Finset.mem_filter.mp hb).2⟩
        have v := Finset.card_le_card sub
        rwa [Finset.card_image_of_injective _ inject] at v
      obtain ⟨s,_,best⟩ := T.exists_max_image (fun j => (level D w k j).card) tn
      have cnt := Finset.card_eq_sum_card_fiberwise inT
      have sum := Finset.sum_le_sum (fun j hj => (bound j).trans (best j hj))
      rw [←cnt] at sum
      simp only [Finset.sum_const,nsmul_eq_mul] at sum
      have gsum := sum.trans (Nat.mul_le_mul_right _ ts)
      change 3*(Fintype.card ↥D)^k≤4*good.card at conc
      simp only [Fintype.card_coe] at conc
      exact ⟨s,level_free D w double gain k s,
        by simpa only [Nat.mul_assoc] using conc.trans (Nat.mul_le_mul_left 4 gsum)⟩
    · have dz := Finset.not_nonempty_iff_eq_empty.mp inhabited
      subst D
      obtain ⟨s,_,leg,h⟩ := FiniteHeightProduct.exists_cap ∅ w U cap double gain k
      refine ⟨s,leg,?_⟩
      cases k with
      | zero =>
        simp only [pow_zero,zero_mul,zero_add,one_mul] at h ⊢
        have large : 4≤4*(2*(U*r)+1) := by omega
        have both := Nat.mul_le_mul large h
        omega
      | succ k => simp
  · have rz : U=0 := by omega
    subst U
    obtain ⟨s,_,leg,h⟩ := FiniteHeightProduct.exists_cap D w 0 cap double gain k
    refine ⟨s,leg,?_⟩
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.one_mul,Nat.mul_one] at h ⊢
    omega

#print axioms exists_cap
end
end FiniteHeightConcentration
