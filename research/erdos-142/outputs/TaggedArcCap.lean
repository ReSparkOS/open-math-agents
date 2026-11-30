import Mathlib.Tactic

namespace TaggedArcCap

/-- The original relation may be an ordinary or a modular midpoint relation. -/
def CapFor {G : Type*} (row : G → G → G → Prop) (S : Set G) : Prop :=
  ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → row x y z → x = y ∧ z = y

def ModRow (q x y z : ℤ) : Prop := q ∣ x + z - 2*y

/-- A real phase in the open quarter-arc around the integer tag modulo q. -/
def InArc (q tag : ℤ) (phase : ℝ) : Prop :=
  ∃ k : ℤ, |phase - tag - (q : ℝ)*k| < 1/4

/-- Rounding a real modular row in three strict quarter-arcs leaves its tag
defect divisible by q. All three choices of period representative are free. -/
theorem quarter_round {q a b c : ℤ} {x y z : ℝ}
    (hx : InArc q a x) (hy : InArc q b y) (hz : InArc q c z)
    (hrow : ∃ t : ℤ, x + z - 2*y = (q : ℝ)*t) : ModRow q a b c := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  obtain ⟨t, ht⟩ := hrow
  obtain ⟨hil, hir⟩ := abs_lt.mp hi
  obtain ⟨hjl, hjr⟩ := abs_lt.mp hj
  obtain ⟨hkl, hkr⟩ := abs_lt.mp hk
  let u : ℤ := a + c - 2*b - q*(t-i-k+2*j)
  have he : (u : ℝ) =
      -(x-a-(q:ℝ)*i) - (z-c-(q:ℝ)*k) + 2*(y-b-(q:ℝ)*j) := by
    dsimp [u]
    push_cast
    linear_combination ht
  have hul : (-1:ℝ) < (u:ℝ) := by rw [he]; linarith
  have hur : (u:ℝ) < 1 := by rw [he]; linarith
  have hil' : (-1:ℤ) < u := by exact_mod_cast hul
  have hir' : u < (1:ℤ) := by exact_mod_cast hur
  have hu : u = 0 := by omega
  exact ⟨t-i-k+2*j, sub_eq_zero.mp hu⟩

def Selected {G : Type*} (q : ℤ) (phase : G → ℝ) (tags : Set ℤ)
    (fiber : ℤ → Set G) : Set G :=
  {x | ∃ a ∈ tags, x ∈ fiber a ∧ InArc q a (phase x)}

/-- Three independently chosen tag witnesses on an original midpoint row
have one common tag; its particular fiber cap then collapses the original row. -/
theorem selected_cap {G : Type*} {q : ℤ} {phase : G → ℝ}
    {tags : Set ℤ} {fiber : ℤ → Set G} {row : G → G → G → Prop}
    (hphase : ∀ ⦃x y z⦄, row x y z →
      ∃ t : ℤ, phase x + phase z - 2*phase y = (q:ℝ)*t)
    (htag : CapFor (ModRow q) tags)
    (hfiber : ∀ a ∈ tags, CapFor row (fiber a)) :
    CapFor row (Selected q phase tags fiber) := by
  rintro x y z ⟨a, ha, hxa, hax⟩ ⟨b, hb, hyb, hby⟩ ⟨c, hc, hzc, hcz⟩ hrow
  obtain ⟨rfl, rfl⟩ := htag ha hb hc (quarter_round hax hby hcz (hphase hrow))
  exact hfiber _ ha hxa hyb hzc hrow

/-- An arbitrary frequency of a genuine cyclic group, expressed on integer
representatives. The input filters may be completely different at each tag. -/
theorem cyclic_selector {p q : ℤ} (hp : p ≠ 0) (frequency : ℤ)
    {tags : Set ℤ} {fiber : ℤ → Set ℤ}
    (htag : CapFor (ModRow q) tags) (hfiber : ∀ a ∈ tags, CapFor (ModRow p) (fiber a)) :
    CapFor (ModRow p)
      (Selected q (fun x : ℤ => (q:ℝ)*frequency*x/p) tags fiber) := by
  apply selected_cap _ htag hfiber
  intro x y z hrow
  obtain ⟨k, hk⟩ := hrow
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  have hk' : (x:ℝ) + z - 2*y = (p:ℝ)*k := by exact_mod_cast hk
  refine ⟨frequency*k, ?_⟩
  push_cast
  field_simp [hp']
  linear_combination (q:ℝ)*frequency*hk'

/-- Translating the physical phase of every site by the same offset preserves
the modular row identity. This is the affine phase used by the selector. -/
theorem cyclic_affine_selector {p q : ℤ} (hp : p ≠ 0) (frequency offset : ℤ)
    {tags : Set ℤ} {fiber : ℤ → Set ℤ}
    (htag : CapFor (ModRow q) tags) (hfiber : ∀ a ∈ tags, CapFor (ModRow p) (fiber a)) :
    CapFor (ModRow p)
      (Selected q (fun x : ℤ => (q:ℝ)*(frequency*x + offset)/p) tags fiber) := by
  apply selected_cap _ htag hfiber
  intro x y z hrow
  obtain ⟨k, hk⟩ := hrow
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  have hk' : (x:ℝ) + z - 2*y = (p:ℝ)*k := by exact_mod_cast hk
  refine ⟨frequency*k, ?_⟩
  push_cast
  field_simp [hp']
  linear_combination (q:ℝ)*frequency*hk'

#print axioms quarter_round
#print axioms selected_cap
#print axioms cyclic_selector
#print axioms cyclic_affine_selector

end TaggedArcCap
