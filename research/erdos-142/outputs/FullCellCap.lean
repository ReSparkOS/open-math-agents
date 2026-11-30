import TaggedArcCap

namespace FullCellCap

open TaggedArcCap (CapFor)

/-- The integer tag defect, modulo its period, has a residual in {-1,0,1}. -/
def NearRow (q a b c : ℤ) : Prop :=
  ∃ n e : ℤ, a + c - 2*b = q*n + e ∧ -1 ≤ e ∧ e ≤ 1

def InCell (q a : ℤ) (trim x : ℝ) : Prop :=
  ∃ i : ℤ, |x - a - (q:ℝ)*i| < 1/2 - trim

/-- Trimming each side by tau pays for a physical row error of at most 4 tau. -/
theorem trimmed_round {q a b c : ℤ} {τ x y z : ℝ}
    (hx : InCell q a τ x) (hy : InCell q b τ y) (hz : InCell q c τ z)
    (hr : ∃ k : ℤ, |x + z - 2*y - (q:ℝ)*k| ≤ 4*τ) : NearRow q a b c := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨l, hl⟩ := hz
  obtain ⟨k, hk⟩ := hr
  obtain ⟨hi₁, hi₂⟩ := abs_lt.mp hi
  obtain ⟨hj₁, hj₂⟩ := abs_lt.mp hj
  obtain ⟨hl₁, hl₂⟩ := abs_lt.mp hl
  obtain ⟨hk₁, hk₂⟩ := abs_le.mp hk
  let n := k-i-l+2*j
  let e := a+c-2*b-q*n
  have he : (e:ℝ) = (x+z-2*y-(q:ℝ)*k) -
      (x-a-(q:ℝ)*i) - (z-c-(q:ℝ)*l) + 2*(y-b-(q:ℝ)*j) := by
    dsimp [e,n]
    push_cast
    ring
  have he₁ : (-2:ℝ) < (e:ℝ) := by rw [he]; linarith
  have he₂ : (e:ℝ) < 2 := by rw [he]; linarith
  have h₁ : (-2:ℤ) < e := by exact_mod_cast he₁
  have h₂ : e < (2:ℤ) := by exact_mod_cast he₂
  refine ⟨n,e,?_,by omega,by omega⟩
  dsimp [e]
  ring

theorem full_round {q a b c : ℤ} {x y z : ℝ}
    (hx : InCell q a 0 x) (hy : InCell q b 0 y) (hz : InCell q c 0 z)
    (hr : ∃ k : ℤ, x+z-2*y = (q:ℝ)*k) : NearRow q a b c := by
  obtain ⟨k,hk⟩ := hr
  exact trimmed_round hx hy hz ⟨k, by simp [hk]⟩

def Selected {G : Type*} (q : ℤ) (τ : ℝ) (phase : G → ℝ)
    (tags : Set ℤ) (fiber : ℤ → Set G) : Set G :=
  {x | ∃ a ∈ tags, x ∈ fiber a ∧ InCell q a τ (phase x)}

theorem selected_cap {G : Type*} {q : ℤ} {τ : ℝ} {phase : G → ℝ}
    {tags : Set ℤ} {fiber : ℤ → Set G} {row : G → G → G → Prop}
    (hphase : ∀ ⦃x y z⦄, row x y z →
      ∃ k : ℤ, |phase x + phase z - 2*phase y - (q:ℝ)*k| ≤ 4*τ)
    (htags : CapFor (NearRow q) tags)
    (hfiber : ∀ a ∈ tags, CapFor row (fiber a)) :
    CapFor row (Selected q τ phase tags fiber) := by
  rintro x y z ⟨a,ha,hxa,hia⟩ ⟨b,hb,hyb,hib⟩ ⟨c,hc,hzc,hic⟩ hr
  obtain ⟨rfl,rfl⟩ := htags ha hb hc (trimmed_round hia hib hic (hphase hr))
  exact hfiber _ ha hxa hyb hzc hr

noncomputable def phase {p : ℕ} (q frequency offset : ℤ) (x : ZMod p) : ℝ :=
  (q:ℝ)*((frequency:ℝ)*x.val+offset)/p

def CyclicRow {p : ℕ} (x y z : ZMod p) : Prop := x+z-2*y=0

def UnitDefect {p : ℕ} (x y z : ZMod p) : Prop :=
  ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ x+z-2*y=(e:ZMod p)

private theorem phase_defect {p : ℕ} [NeZero p] (q frequency offset : ℤ)
    {x y z : ZMod p} {e : ℤ} (hr : x+z-2*y=(e:ZMod p)) :
    ∃ k : ℤ, phase q frequency offset x + phase q frequency offset z -
      2*phase q frequency offset y - (q:ℝ)*k = (q:ℝ)*frequency*e/p := by
  have hdiv : (p:ℤ) ∣ (x.val:ℤ)+z.val-2*(y.val:ℤ)-e := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val, sub_eq_zero] using hr
  obtain ⟨k,hk⟩ := hdiv
  have hk' : (x.val:ℝ)+(z.val:ℝ)-2*(y.val:ℝ)-e = (p:ℝ)*k := by
    exact_mod_cast hk
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  refine ⟨frequency*k,?_⟩
  unfold phase
  push_cast
  field_simp [hp]
  linear_combination (q:ℝ)*frequency*hk'

/-- Ordinary modular APs on the actual cyclic group, at full cell width. -/
theorem cyclic_affine_selector {p : ℕ} [NeZero p] (q frequency offset : ℤ)
    {tags : Set ℤ} {fiber : ℤ → Set (ZMod p)}
    (htags : CapFor (NearRow q) tags)
    (hfiber : ∀ a ∈ tags, CapFor CyclicRow (fiber a)) :
    CapFor CyclicRow (Selected q 0 (phase q frequency offset) tags fiber) := by
  apply selected_cap _ htags hfiber
  intro x y z hr
  obtain ⟨k,hk⟩ := phase_defect q frequency offset (e:=0) (by simpa [CyclicRow] using hr)
  exact ⟨k,by simp [hk]⟩

/-- If base fibers already exclude physical defects 0 and ±1, the trimmed
selector preserves this stronger property. Frequency and offset are arbitrary
integers; the explicit size condition accounts for the phase amplification. -/
theorem cyclic_unit_selector {p : ℕ} [NeZero p] (q frequency offset : ℤ)
    {τ : ℝ} (ht : |(q:ℝ)*frequency/(p:ℝ)| ≤ 4*τ)
    {tags : Set ℤ} {fiber : ℤ → Set (ZMod p)}
    (htags : CapFor (NearRow q) tags)
    (hfiber : ∀ a ∈ tags, CapFor UnitDefect (fiber a)) :
    CapFor UnitDefect (Selected q τ (phase q frequency offset) tags fiber) := by
  apply selected_cap _ htags hfiber
  intro x y z hr
  obtain ⟨e,hel,her,he⟩ := hr
  obtain ⟨k,hk⟩ := phase_defect q frequency offset he
  refine ⟨k,?_⟩
  rw [hk]
  have he' : e=-1 ∨ e=0 ∨ e=1 := by omega
  rcases he' with rfl|rfl|rfl
  · simpa [neg_div] using ht
  · simpa using (le_trans (abs_nonneg _) ht)
  · simpa using ht

#print axioms trimmed_round
#print axioms full_round
#print axioms selected_cap
#print axioms cyclic_affine_selector
#print axioms cyclic_unit_selector

end FullCellCap
