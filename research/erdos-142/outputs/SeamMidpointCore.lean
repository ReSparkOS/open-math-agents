import SeamPoleMass
import SeamRelativeHeight

namespace SeamMidpointCore
open RefinedRowGeometry (Pt ModRow)
open RefinedTileHeight (chord)

structure Node where
  x : ℚ
  y : ℚ
  g : ℕ
  a : ℕ
  b : ℕ
deriving Inhabited

def get (s : Array Node) (i : ℕ) : Node := (s[i]?).getD default
def point (v : Node) (d : Pt) : Pt := ((v.x:ℝ)+d.1,(v.y:ℝ)+d.2)
noncomputable def centre (d : Pt) : Pt := (3/10+d.1,83/160+d.2)
abbrev Cell := RationalTrapezoidMass.Cell
def eps : ℚ := 1/100000
def fits (c : Cell) (v : Node) : Prop :=
    c.l+eps<v.x ∧ v.x+eps<c.r ∧ c.m*v.x+c.b+(|c.m|+1)*eps<v.y ∧
    v.y+(|c.M|+1)*eps<c.M*v.x+c.B
instance (c : Cell) (v : Node) : Decidable (fits c v) := by unfold fits; infer_instance
def win (cs : List Cell) (i : ℕ) (v : Node) : Bool :=
  match cs[i]? with
  | some c => decide (fits c v)
  | none => false
def geo (v : Node) : Bool :=
  if v.g=42 then decide (v.x=3/10 ∧ v.y=83/160)
  else if v.g<24 then win SeamPoleMass.cells v.g v
  else win HorizonCornerBase.cells (v.g-24) v &&
    decide ((13/50)*(v.x-191/300)+(1+13/50)*eps<v.y)

private theorem perturb (m x y : ℝ) {d : Pt} (hx : |d.1|≤(eps:ℝ)) (hy : |d.2|≤(eps:ℝ))
    (gap : m*x+(|m|+1)*(eps:ℝ)<y) : m*(x+d.1)<y+d.2 := by
  have t := mul_le_mul_of_nonneg_left hx (abs_nonneg m)
  rw [←abs_mul] at t
  linarith only [(le_abs_self (m*d.1)).trans t, (abs_le.mp hy).1,gap,
    show m*(x+d.1)=m*x+m*d.1 by ring]

private theorem sound_win {cs : List Cell} {i v} {d : Pt} (hx : |d.1|≤(eps:ℝ))
    (hy : |d.2|≤(eps:ℝ)) (w : win cs i v=true) :
    point v d∈RationalTrapezoidMass.window cs := by
  unfold win at w
  split at w
  next c h =>
    have hmem : c∈cs := List.mem_of_getElem? h
    obtain ⟨l,r,lo,hi⟩ := of_decide_eq_true w
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨c,hmem,?_,?_,?_⟩
    · constructor
      · have a : (c.l:ℝ)+eps<v.x := by exact_mod_cast l
        dsimp [point]; linarith only [a,(abs_le.mp hx).1]
      · have a : (v.x:ℝ)+eps<c.r := by exact_mod_cast r
        dsimp [point]; linarith only [a,(abs_le.mp hx).2]
    · have a : (c.m:ℝ)*v.x+c.b+(|((c.m:ℝ))|+1)*eps<v.y := by exact_mod_cast lo
      have h := perturb (c.m:ℝ) v.x ((v.y:ℝ)-c.b) hx hy (by linarith only [a])
      dsimp [point]; linarith only [h]
    · have a : (v.y:ℝ)+(|((c.M:ℝ))|+1)*eps<(c.M:ℝ)*v.x+c.B := by exact_mod_cast hi
      have t := mul_le_mul_of_nonneg_left hx (abs_nonneg (c.M:ℝ))
      rw [←abs_mul] at t
      dsimp [point]
      linarith only [neg_abs_le ((c.M:ℝ)*d.1),t,(abs_le.mp hy).2,a,
        show (c.M:ℝ)*(v.x+d.1)=(c.M:ℝ)*v.x+(c.M:ℝ)*d.1 by ring]
  next => contradiction

theorem sound_geo {v} {d : Pt} (hx : |d.1|≤(eps:ℝ)) (hy : |d.2|≤(eps:ℝ))
    (ok : geo v=true) : point v d∈SeamPoleMass.witness ∪ {centre d} := by
  unfold geo at ok
  split at ok
  · obtain ⟨a,b⟩ := of_decide_eq_true ok
    right; simp [point,centre,a,b]
  · split at ok
    · exact Or.inl (Or.inr (sound_win hx hy ok))
    · obtain ⟨w,crop⟩ := Bool.and_eq_true_iff.mp ok
      refine Or.inl (Or.inl ⟨Or.inl (Or.inl (sound_win hx hy w)),?_⟩)
      have c : (13/50:ℝ)*(v.x-191/300)+(1+13/50)*eps<v.y := by
        have raw := of_decide_eq_true crop
        have lifted := (Rat.cast_lt (K:=ℝ)).mpr raw
        push_cast at lifted
        exact lifted
      have h := perturb (13/50) (v.x-191/300) v.y hx hy (by
        norm_num [abs_of_nonneg] at *; linarith only [c])
      dsimp [point]; linarith only [h]

def carry (x : ℚ) : Prop := x= -1 ∨ x=0 ∨ x=1
instance (x : ℚ) : Decidable (carry x) := by unfold carry; infer_instance
private theorem liftcarry {x : ℚ} (h : carry x) : ∃ k : ℤ, (x:ℝ)=k := by
  rcases h with h|h|h
  · exact ⟨-1,by rw [h]; norm_num⟩
  · exact ⟨0,by rw [h]; norm_num⟩
  · exact ⟨1,by rw [h]; norm_num⟩

def valid (s : Array Node) (i : ℕ) : Bool := Id.run do
  let v := get s i
  let a := get s v.a
  let b := get s v.b
  return geo v && decide (v.a<s.size ∧ v.b<s.size ∧
    carry (a.x+b.x-2*v.x) ∧ carry (a.y+b.y-2*v.y) ∧ (a.x≠b.x ∨ a.y≠b.y))

theorem exclude (s : Array Node) (ne : 0<s.size) (cert : ∀ i : Fin s.size, valid s i=true)
    (d : Pt) (hx : |d.1|≤(eps:ℝ)) (hy : |d.2|≤(eps:ℝ)) (H : Pt → ℝ) :
    ¬SeamRelativeHeight.Good H (SeamPoleMass.witness ∪ {centre d}) := by
  classical
  intro gain
  let f (i : Fin s.size) := H (point (get s i) d)
  obtain ⟨i,_,mx⟩ := Finset.exists_max_image Finset.univ f
    (Finset.univ_nonempty_iff.mpr ⟨⟨0,ne⟩⟩)
  let m := get s i
  let a := get s m.a
  let b := get s m.b
  have ok (j : Fin s.size) := (Bool.and_eq_true_iff.mp (cert j)).1
  obtain ⟨ia,ib,rx,ry,distinct⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (cert i)).2
  obtain ⟨k,kx⟩ := liftcarry rx
  obtain ⟨l,ly⟩ := liftcarry ry
  change ((a.x+b.x-2*m.x:ℚ):ℝ)=k at kx
  change ((a.y+b.y-2*m.y:ℚ):ℝ)=l at ly
  push_cast at kx ly
  have row : ModRow (point a d) (point m d) (point b d) := by
    refine ⟨k,l,?_,?_⟩ <;> dsimp [point] <;> linarith only [kx,ly]
  have cost : 0<chord (point a d) (point b d) := by
    dsimp [chord,point]
    rcases distinct with ex|ey
    · have diff : (a.x:ℝ)≠b.x := by exact_mod_cast ex
      have n : (a.x:ℝ)+d.1-(b.x+d.1)≠0 := by intro h; apply diff; linarith only [h]
      positivity
    · have diff : (a.y:ℝ)≠b.y := by exact_mod_cast ey
      have n : (a.y:ℝ)+d.2-(b.y+d.2)≠0 := by intro h; apply diff; linarith only [h]
      positivity
  have g := gain _ (sound_geo hx hy (ok ⟨m.a,ia⟩)) _ (sound_geo hx hy (ok i))
    _ (sound_geo hx hy (ok ⟨m.b,ib⟩)) row
  have h1 : H (point a d)≤H (point m d) := mx ⟨m.a,ia⟩ (Finset.mem_univ _)
  have h2 : H (point b d)≤H (point m d) := mx ⟨m.b,ib⟩ (Finset.mem_univ _)
  linarith only [g,h1,h2,cost]

#print axioms exclude
end SeamMidpointCore
