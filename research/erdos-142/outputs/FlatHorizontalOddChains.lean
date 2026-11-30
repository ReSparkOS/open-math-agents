import OrderedHeightRows
import FlatCornerFootprint

/-! A closed unit-weight midpoint certificate on (m+3)/2 consecutive
horizontal sites of mesh 1/m, for every positive odd m=2k+1. -/
namespace FlatHorizontalOddChains
open FlatCornerGeometry FlatCornerTile OrderedHeightRows
open RefinedTileHeight (chord)
noncomputable section
set_option maxHeartbeats 3000000

def step (k : ℕ) : ℝ := 1/(2*(k:ℝ)+1)
def site (x y : ℝ) (d : ℝ) (j : ℕ) : Pt := (x+(j:ℝ)*d,y)

private theorem telescope (H : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (H j+H (j+2)-2*H (j+1)) =
      H 0-H 1-H k+H (k+1) := by
  induction k with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ,ih]; ring

/-- The two closing rows supply one unit carry each. They and the k usual
rows telescope to a positive ordinary chord requirement on the left. -/
theorem odd_chain {S : Set Pt} (x y : ℝ) (k : ℕ)
    (kept : ∀ j≤k+1, site x y (step k) j ∈ S) : ¬∃ H, pays S H := by
  rintro ⟨H,pay⟩
  let d := step k
  let P := site x y d
  let h := H ∘ P
  have dp : 0<d := by dsimp [d,step]; positivity
  have scale : (2*(k:ℝ)+1)*d=1 := by
    dsimp [d,step]
    field_simp
  have ord (j : ℕ) : ModRow (P j) (P (j+1)) (P (j+2)) := by
    refine ⟨0,0,?_,?_⟩ <;> dsimp [P,site] <;> push_cast <;> ring
  have first : ModRow (P k) (P 0) (P (k+1)) := by
    refine ⟨1,0,?_,?_⟩ <;> dsimp [P,site] <;> push_cast <;> linarith only [scale]
  have last : ModRow (P 0) (P (k+1)) (P 1) := by
    refine ⟨-1,0,?_,?_⟩ <;> dsimp [P,site] <;> push_cast <;> linarith only [scale]
  have costOrd (j : ℕ) : chord (P j) (P (j+2))=4*d^2 := by
    dsimp [P,site,chord]; push_cast; ring
  have costFirst : chord (P k) (P (k+1))=d^2 := by
    dsimp [P,site,chord]; push_cast; ring
  have costLast : chord (P 0) (P 1)=d^2 := by
    dsimp [P,site,chord]; push_cast; ring
  have gainOrd (j : ℕ) (hj : j<k) : 4*d^2≤h j+h (j+2)-2*h (j+1) := by
    have m := pay _ (kept j (by omega)) _ (kept (j+1) (by omega))
      _ (kept (j+2) (by omega)) (ord j)
    rwa [costOrd] at m
  have summed := Finset.sum_le_sum (s:=Finset.range k)
    (fun j hj => gainOrd j (Finset.mem_range.mp hj))
  rw [telescope] at summed
  have m0 := pay _ (kept k (by omega)) _ (kept 0 (by omega)) _ (kept (k+1) le_rfl) first
  have m1 := pay _ (kept 0 (by omega)) _ (kept (k+1) le_rfl) _ (kept 1 (by omega)) last
  rw [costFirst] at m0
  rw [costLast] at m1
  change d^2 ≤ h k+h (k+1)-2*h 0 at m0
  change d^2 ≤ h 0+h 1-2*h (k+1) at m1
  have nn : 0≤∑ _j ∈ Finset.range k, 4*d^2 := Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith only [nn.trans summed,m0,m1,sq_pos_of_pos dp]

/-- Any partner outside the two closed sum gaps is already old or in the
unguarded low tag-10 strip. The ordinate, capped sum, and abscissa range
are the only geometric inputs to this lemma. -/
theorem partner_mem {x y : ℝ} (xlow : 1/2<x) (xhigh : x<1)
    (ylow : 5/24<y) (yhigh : y<13/30) (sumcap : x+y<4/3)
    (seam₁ : x+y<13/12 ∨ 13/12+ε<x+y)
    (seam₂ : x+y<29/24 ∨ 29/24+ε/2<x+y) :
    tile scorePatch (x,y) := by
  rcases seam₂ with low|high
  · left
    refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,low,?_⟩
    rcases seam₁ with lower|higher
    · left
      exact ⟨xlow,by linarith,lower,by dsimp [δ]; linarith⟩
    · right; left
      exact ⟨xlow,by dsimp [ξ,ε]; linarith,higher⟩
  · right
    refine ⟨(2*x-1,2*y),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,ε]
      dsimp [ε] at high
      refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith,
        by linarith,Or.inl (by linarith)⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]

def proposed (ρ u : ℝ) : Pt := (1/2-ρ,1/3+u)
def zeroBase (ρ u : ℝ) : Pt := (1-2*ρ,2/3+2*u)

theorem extra_zero {ρ u d : ℝ} (_hd : d≤1/5) (hp : 0<ρ) (hr : ρ<d)
    (ul : ρ-1/8+ε/2<u) (uh : u<ρ-d/2) :
    strip (zeroBase ρ u) ∧ proposed ρ u=lift (zeroBase ρ u) 0 0 ∧
    ¬scorePatch (zeroBase ρ u) := by
  have ep : 0<ε := by norm_num [ε]
  have rr : (1/4:ℝ)≤roof ρ := by
    unfold roof shoulder
    exact le_min (by linarith) (le_min (by norm_num) (le_max_left _ _))
  have den : 0<C-ρ := by dsimp [C,ε]; linarith
  have endden : 0<C-2*ρ := by dsimp [C,ε]; linarith
  have af : a (zeroBase ρ u)=2*ρ := by dsimp [a,zeroBase,RefinedRowGeometry.a]; ring
  have nf : n (zeroBase ρ u)=1/4+2*(u-ρ) := by dsimp [n,zeroBase]; ring
  refine ⟨?_,?_,?_⟩
  · unfold strip
    rw [af,nf]
    refine ⟨?_,by linarith,by linarith,by linarith,Or.inl (by linarith)⟩
    dsimp [zeroBase,unitOpen,RefinedRowGeometry.unitOpen]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · ext <;> dsimp [proposed,zeroBase,lift,RefinedRowGeometry.lift] <;> ring
  · unfold scorePatch
    rw [af,nf,show 2*ρ/2=ρ by ring]
    have t := mul_lt_mul_of_pos_right (show 1/4+2*(u-ρ)<1/4-ρ by linarith) den
    have z := mul_pos hp (show 0<C-ρ-1/4 by dsimp [C,ε]; linarith)
    have f := mul_le_mul_of_nonneg_right rr endden.le
    have upper := mul_nonneg ep.le (mul_nonneg (le_trans (by norm_num) rr) endden.le)
    nlinarith only [t,z,f,upper]

/-- A common interval of valid vertical phases for each odd denominator;
only sites at the two explicit sum seams are omitted. -/
theorem forbidden {k : ℕ} (hk : 2≤k) {ρ u : ℝ}
    (rl : step k/2<ρ) (ru : ρ<step k)
    (ul : ρ-1/8+ε/2<u) (uh : u<ρ-step k/2)
    (seams : ∀ j : ℕ, 1≤j → j≤k+1 →
      let p := site (1/2-ρ) (1/3+u) (step k) j
      (p.1+p.2<13/12 ∨ 13/12+ε<p.1+p.2) ∧
      (p.1+p.2<29/24 ∨ 29/24+ε/2<p.1+p.2))
    {S : Set Pt} (kept : {p | tile scorePatch p}⊆S) (ins : proposed ρ u∈S) :
    ¬∃ H, pays S H := by
  apply odd_chain (1/2-ρ) (1/3+u) k
  intro j hj
  by_cases z : j=0
  · subst j
    simpa [site,proposed] using ins
  have j1 : 1≤j := by omega
  have kj : (j:ℝ)≤(k:ℝ)+1 := by exact_mod_cast hj
  have k2 : (2:ℝ)≤k := by exact_mod_cast hk
  have lp : (0:ℝ)<step k := by unfold step; positivity
  have ep : 0<ε := by norm_num [ε]
  have lc : step k≤1/5 := by
    unfold step
    apply (div_le_iff₀ (show (0:ℝ)<2*(k:ℝ)+1 by positivity)).mpr
    linarith
  have prod : (2*(k:ℝ)+1)*step k=1 := by
    dsimp [step]; field_simp
  have lo := mul_le_mul_of_nonneg_right (show (1:ℝ)≤j by exact_mod_cast j1) lp.le
  have hi := mul_le_mul_of_nonneg_right kj lp.le
  let p := site (1/2-ρ) (1/3+u) (step k) j
  change p∈S
  apply kept
  obtain ⟨s₁,s₂⟩ := seams j j1 hj
  apply partner_mem (x:=p.1) (y:=p.2) _ _ _ _ _ s₁ s₂
  all_goals dsimp [p,site]; linarith

#print axioms extra_zero
#print axioms forbidden
#print axioms odd_chain
#print axioms partner_mem
end
end FlatHorizontalOddChains
