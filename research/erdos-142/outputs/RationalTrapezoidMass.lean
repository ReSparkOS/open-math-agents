import RefinedTileArea

/-! Exact rational certificates for a union of disjoint open vertical trapezoids. -/
namespace RationalTrapezoidMass
open MeasureTheory Set
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered covered_measurable
  total inner_volume from RefinedTileArea

structure Cell where
  l : ℚ
  r : ℚ
  m : ℚ
  b : ℚ
  M : ℚ
  B : ℚ

def Cell.area (c : Cell) : ℚ :=
  (c.r-c.l)*((c.M-c.m)*(c.l+c.r)+2*(c.B-c.b))/2

def Cell.valid (c : Cell) : Prop :=
  c.l ≤ c.r ∧ 0 ≤ (c.M-c.m)*c.l+(c.B-c.b) ∧ 0 ≤ (c.M-c.m)*c.r+(c.B-c.b)

def Cell.below (s t : Cell) : Prop :=
  (s.M-t.m)*(max s.l t.l)+(s.B-t.b) ≤ 0 ∧ (s.M-t.m)*(min s.r t.r)+(s.B-t.b) ≤ 0

def Cell.separated (s t : Cell) : Prop :=
  s.r ≤ t.l ∨ t.r ≤ s.l ∨ s.below t ∨ t.below s

instance (s : Cell) : Decidable s.valid := by unfold Cell.valid; infer_instance
instance (s t : Cell) : Decidable (s.below t) := by unfold Cell.below; infer_instance
instance (s t : Cell) : Decidable (s.separated t) := by unfold Cell.separated; infer_instance

def Cell.decode (c : Cell) : Strip := Strip.mk c.l c.r c.m c.b c.M c.B
def window (cs : List Cell) : Set (ℝ × ℝ) := covered false (cs.map Cell.decode)
def mass (cs : List Cell) : ℚ := (cs.map Cell.area).sum

def Cell.contains (c : Cell) (p : ℝ × ℝ) : Prop :=
  ((c.l:ℝ)<p.1 ∧ p.1<c.r) ∧ ((c.m:ℝ)*p.1+c.b<p.2) ∧ p.2<(c.M:ℝ)*p.1+c.B

theorem mem_window_iff {cs : List Cell} {p : ℝ × ℝ} :
    p ∈ window cs ↔ ∃ c ∈ cs, c.contains p := by
  induction cs with
  | nil => simp [window,covered]
  | cons c cs ih =>
    change c.contains p ∨ p ∈ window cs ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,h⟩)
      · exact ⟨c,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,h⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩

private theorem linear_le {l r x m b : ℝ} (hx : l ≤ x) (hX : x ≤ r)
    (hl : m*l+b ≤ 0) (hr : m*r+b ≤ 0) : m*x+b ≤ 0 := by
  rcases le_total m 0 with h|h
  · linarith only [hl,mul_le_mul_of_nonpos_left hx h]
  · linarith only [hr,mul_le_mul_of_nonneg_left hX h]

private theorem decode_valid {c : Cell} (v : c.valid) : Strip.valid c.decode := by
  obtain ⟨le,vl,vr⟩ := v
  refine ⟨by change (c.l:ℝ) ≤ c.r; exact_mod_cast le,?_⟩
  rintro x ⟨hx,hX⟩
  change (c.m:ℝ)*x+c.b ≤ (c.M:ℝ)*x+c.B
  have l : 0 ≤ ((c.M:ℝ)-c.m)*c.l+((c.B:ℝ)-c.b) := by exact_mod_cast vl
  have r : 0 ≤ ((c.M:ℝ)-c.m)*c.r+((c.B:ℝ)-c.b) := by exact_mod_cast vr
  have t := linear_le (m:=(c.m:ℝ)-c.M) (b:=(c.b:ℝ)-c.B) hx hX
    (by dsimp [Cell.decode]; linarith only [l]) (by dsimp [Cell.decode]; linarith only [r])
  linarith only [t]

private theorem below_disjoint {s t : Cell} (h : s.below t) :
    Disjoint (Strip.region s.decode false) (Strip.region t.decode false) := by
  apply disjoint_left.mpr
  rintro p ⟨⟨hl,hr⟩,_,hu⟩ ⟨⟨HL,HR⟩,hb,_⟩
  change p.2 < (s.M:ℝ)*p.1+s.B at hu
  change (t.m:ℝ)*p.1+t.b < p.2 at hb
  have l : ((s.M:ℝ)-t.m)*(max (s.l:ℝ) t.l)+((s.B:ℝ)-t.b) ≤ 0 := by exact_mod_cast h.1
  have r : ((s.M:ℝ)-t.m)*(min (s.r:ℝ) t.r)+((s.B:ℝ)-t.b) ≤ 0 := by exact_mod_cast h.2
  have z := linear_le (x:=p.1) (max_le hl.le HL.le) (le_min hr.le HR.le) l r
  linarith only [z,hu,hb]

private theorem decode_separated {s t : Cell} (h : s.separated t) :
    Disjoint (Strip.region s.decode false) (Strip.region t.decode false) := by
  rcases h with a|b|x|y
  · apply disjoint_left.mpr
    rintro p ⟨⟨_,hi⟩,_,_⟩ ⟨⟨lo,_⟩,_,_⟩
    have q : (s.r:ℝ) ≤ t.l := by exact_mod_cast a
    exact (lt_asymm (hi.trans_le q) lo)
  · apply disjoint_left.mpr
    rintro p ⟨⟨lo,_⟩,_,_⟩ ⟨⟨_,hi⟩,_,_⟩
    have q : (t.r:ℝ) ≤ s.l := by exact_mod_cast b
    exact (lt_asymm (hi.trans_le q) lo)
  · exact below_disjoint x
  · exact (below_disjoint y).symm

private theorem area_nonneg {c : Cell} (v : c.valid) : 0 ≤ c.area := by
  obtain ⟨lr,l,r⟩ := v
  unfold Cell.area
  apply div_nonneg _ (by norm_num)
  apply mul_nonneg (sub_nonneg.mpr lr)
  linarith only [l,r]

private theorem decode_area (c : Cell) : Strip.area c.decode = (c.area:ℝ) := by
  simp only [Cell.decode,Strip.area,Cell.area,Rat.cast_div,Rat.cast_mul,
    Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
  ring

private theorem total_eq (cs : List Cell) (hv : ∀ c ∈ cs, c.valid) :
    total (cs.map Cell.decode) = ENNReal.ofReal (mass cs : ℝ) := by
  induction cs with
  | nil => simp [total,mass]
  | cons c cs ih =>
    have h := area_nonneg (hv c (by simp))
    have hi := ih (fun t ht => hv t (by simp [ht]))
    simp only [mass,List.map_cons,List.sum_cons,Rat.cast_add,total,hi,decode_area]
    rw [ENNReal.ofReal_add (by exact_mod_cast h)]
    · change 0 ≤ (mass cs:ℝ)
      exact_mod_cast List.sum_nonneg (fun b hb => by
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
        exact area_nonneg (hv d (by simp [hd])))

theorem volume_window (cs : List Cell) (hv : ∀ c ∈ cs, c.valid)
    (sep : cs.Pairwise Cell.separated) : volume (window cs) = ENNReal.ofReal (mass cs : ℝ) := by
  unfold window
  rw [inner_volume _ _ (sep.map Cell.decode (fun _ _ h => decode_separated h)),total_eq cs hv]
  intro t ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  exact decode_valid (hv c hc)

theorem measurable_window (cs : List Cell) : MeasurableSet (window cs) := covered_measurable ..
end RationalTrapezoidMass
