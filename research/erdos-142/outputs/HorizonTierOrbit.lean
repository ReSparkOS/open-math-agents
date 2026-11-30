import HorizonSeamMass
import RefinedTileHeight

/-! A geometric orbit forbids a uniformly separated, reoptimized upper tier
when the rising seam is vertically doubled up to its roof. -/
namespace HorizonTierOrbit
open RefinedRowGeometry (Pt lift ModRow)
open RationalTrapezoidMass
noncomputable section

def vertex : ℝ := 197089060000057/257640000000000
def roof (X : ℝ) : ℝ := (13/50)*(1+X-2*(191/300))
def floorY : ℝ := 1/100000000
def orbit (X Y : ℝ) : ℕ → ℝ
  | 0 => Y
  | n+1 => (orbit X Y n + 3*roof X)/4

theorem orbit_interior {X Y : ℝ} (lo : floorY<Y) (hi : Y<roof X) (n : ℕ) :
    floorY < orbit X Y n ∧ orbit X Y n < roof X := by
  induction n with
  | zero => exact ⟨lo,hi⟩
  | succ i h => rw [orbit]; rcases h with ⟨a,b⟩; constructor <;> linarith

private theorem zero_site {X Y : ℝ} (lo : 1/2<X) (hi : X<vertex)
    (bot : floorY<Y) (top : Y<roof X) :
    lift (X,Y) 0 0 ∈ HorizonSeamMass.newWitness := by
  apply mem_window_iff.mpr
  refine ⟨HorizonSeamMass.cells[0],List.getElem_mem ..,?_⟩
  norm_num [HorizonSeamMass.cells,Cell.contains,lift]
  dsimp [floorY] at bot
  dsimp [roof] at top
  dsimp [vertex] at hi
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem old_site {X Y : ℝ} (lo : 1/2<X) (hi : X<vertex)
    (bot : floorY<Y) (top : Y<roof X) :
    ((1+X)/2,(Y+3*roof X)/4-Y/2) ∈ HorizonSeamMass.oldWitness := by
  dsimp [vertex] at hi
  dsimp [floorY] at bot
  dsimp [roof] at top ⊢
  refine ⟨Or.inl (Or.inl ?_),by dsimp; linarith⟩
  apply mem_window_iff.mpr
  refine ⟨HorizonCornerBase.cells[2],List.getElem_mem ..,?_⟩
  norm_num [HorizonCornerBase.cells,Cell.contains]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem orbit_geometry {X Y : ℝ} (lo : 1/2<X) (hi : X<vertex)
    (bot : floorY<Y) (top : Y<roof X) (i : ℕ) :
    let E := (X,orbit X Y i)
    let M := (X,orbit X Y (i+1))
    lift E 0 0 ∈ HorizonSeamMass.newWitness ∧
      ∃ o ∈ HorizonSeamMass.oldWitness, ModRow o (lift M 0 0) (lift E 1 0) := by
  have h := orbit_interior bot top i
  refine ⟨zero_site lo hi h.1 h.2,_,old_site lo hi h.1 h.2,1,0,?_,?_⟩
  all_goals norm_num [lift,orbit]; ring

def WeakOn (S : Set Pt) (H : Pt → ℝ) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ z∈S, ModRow x y z → 2*H y ≤ H x + H z

private theorem tie {S : Set Pt} {H : Pt → ℝ} (j : WeakOn S H) (e : Pt)
    (zero : lift e 0 0∈S) (ten : lift e 1 0∈S) : H (lift e 0 0) = H (lift e 1 0) := by
  have r : ModRow (lift e 0 0) (lift e 1 0) (lift e 0 0) := by
    refine ⟨-1,0,?_,?_⟩ <;> norm_num [lift] <;> ring
  have q : ModRow (lift e 1 0) (lift e 0 0) (lift e 1 0) := by
    refine ⟨1,0,?_,?_⟩ <;> norm_num [lift] <;> ring
  linarith only [j _ zero _ ten _ zero r,j _ ten _ zero _ ten q]

theorem orbit_contraction {X Y B : ℝ} {S : Set Pt} {H : Pt → ℝ}
    (lo : 1/2<X) (hi : X<vertex) (bot : floorY<Y) (top : Y<roof X)
    (kept : HorizonSeamMass.witness ⊆ S) (j : WeakOn S H)
    (old_cap : ∀ o ∈ HorizonSeamMass.oldWitness, H o ≤ B) (n : ℕ)
    (ten : ∀ i<n, lift (X,orbit X Y i) 1 0∈S) :
    (2:ℝ)^n * (H (lift (X,orbit X Y n) 0 0) - B) ≤ H (lift (X,Y) 0 0) - B := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have ⟨z,o,ko,row⟩ := orbit_geometry lo hi bot top n
    have hm := (orbit_geometry lo hi bot top (n+1)).1
    have hn := ten n (by omega)
    have eq := tie j _ (kept (Or.inr z)) hn
    have mixed := j _ (kept (Or.inl ko)) _ (kept (Or.inr hm)) _ hn row
    rw [←eq] at mixed
    have step : 2*(H (lift (X,orbit X Y (n+1)) 0 0)-B) ≤
        H (lift (X,orbit X Y n) 0 0)-B := by linarith only [mixed,old_cap o ko]
    have times := mul_le_mul_of_nonneg_left step (by positivity : 0≤(2:ℝ)^n)
    rw [pow_succ,mul_assoc]
    exact times.trans (ih (fun i h => ten i (by omega)))

private theorem cannot_halve (f : ℕ → ℝ) {eps : ℝ} (pos : 0<eps)
    (low : ∀ n, eps ≤ f n) (decay : ∀ n, 2*f (n+1) ≤ f n) : False := by
  have lin (n : ℕ) : f n + (n:ℝ)*eps ≤ f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [low (n+1),decay n,ih]
  obtain ⟨n,hn⟩ := exists_nat_gt (f 0 / eps)
  have hx := (div_lt_iff₀ pos).mp hn
  linarith only [lin n,low n,hx,pos]

/-- Any positive separation of the 00 heights on this orbit contradicts full
10 occupancy of it. No shape, regularity, or upper bound on H is imposed. -/
theorem orbit_has_hole {X Y B eps : ℝ} {S : Set Pt} {H : Pt → ℝ}
    (lo : 1/2<X) (hi : X<vertex) (bot : floorY<Y) (top : Y<roof X)
    (kept : HorizonSeamMass.witness ⊆ S) (j : WeakOn S H)
    (old_cap : ∀ o ∈ HorizonSeamMass.oldWitness, H o ≤ B)
    (pos : 0<eps) (gap : ∀ n, B+eps ≤ H (lift (X,orbit X Y n) 0 0)) :
    ∃ n, lift (X,orbit X Y n) 1 0 ∉ S := by
  by_contra! ten
  apply cannot_halve (fun n => H (lift (X,orbit X Y n) 0 0)-B) pos
  · intro n; linarith only [gap n]
  · intro n
    obtain ⟨z,o,ko,row⟩ := orbit_geometry lo hi bot top n
    have hm := (orbit_geometry lo hi bot top (n+1)).1
    have eq := tie j _ (kept (Or.inr z)) (ten n)
    have mixed := j _ (kept (Or.inl ko)) _ (kept (Or.inr hm)) _ (ten n) row
    rw [←eq] at mixed
    linarith only [mixed,old_cap o ko]

private theorem general_old {X Y W Z : ℝ} (bot : floorY<Y) (wt : Z<roof W)
    (step : 2*(roof W-Z)<roof X-Y)
    (oxlo : 11/19<W+(1-X)/2) (oxhi : W+(1-X)/2<1)
    (above : 191/300<W+(1-X)/2) (ceiling : W+(1-X)/2+roof W<41/38) :
    (W+(1-X)/2,Z-Y/2) ∈ HorizonSeamMass.oldWitness := by
  have wall : (13/50)*(W+(1-X)/2-191/300)<Z-Y/2 := by dsimp [roof] at step; linarith
  refine ⟨Or.inl (Or.inl ?_),wall⟩
  apply mem_window_iff.mpr
  refine ⟨HorizonCornerBase.cells[2],List.getElem_mem ..,?_⟩
  norm_num [HorizonCornerBase.cells,Cell.contains]
  dsimp [floorY] at bot
  exact ⟨⟨oxlo,oxhi⟩,by linarith,by linarith⟩

/-- All fixed-x pairs with later roof deficit strictly below half the first
one give a genuine mixed return, not just adjacent sites of a chosen orbit. -/
theorem arbitrary_vertical_step {X Y Z : ℝ} (lo : 1/2<X) (hi : X<vertex)
    (bot : floorY<Y) (top : Y<roof X) (zb : floorY<Z) (zt : Z<roof X)
    (step : 2*(roof X-Z)<roof X-Y) {S : Set Pt} {H : Pt → ℝ} {B : ℝ}
    (kept : HorizonSeamMass.witness ⊆ S) (j : WeakOn S H)
    (old_cap : ∀ o ∈ HorizonSeamMass.oldWitness, H o ≤ B)
    (ten : lift (X,Y) 1 0∈S) :
    2*(H (lift (X,Z) 0 0)-B) ≤ H (lift (X,Y) 0 0)-B := by
  have v := hi
  dsimp [vertex] at v
  have ceiling : X+(1-X)/2+roof X<41/38 := by dsimp [roof]; linarith
  have ho := general_old bot zt step (by linarith) (by linarith) (by linarith) ceiling
  have row : ModRow (X+(1-X)/2,Z-Y/2) (lift (X,Z) 0 0) (lift (X,Y) 1 0) := by
    refine ⟨1,0,?_,?_⟩ <;> norm_num [lift] <;> ring
  have eq := tie j _ (kept (Or.inr (zero_site lo hi bot top))) ten
  have hr := j _ (kept (Or.inl ho)) _ (kept (Or.inr (zero_site lo hi zb zt))) _ ten row
  rw [←eq] at hr
  linarith only [hr,old_cap _ ho]

/-- Any infinite occupied sequence whose successive roof deficits more than
halve is impossible under a uniform positive tier gap. -/
theorem no_halving_sequence {X B eps : ℝ} (ys : ℕ → ℝ)
    (lo : 1/2<X) (hi : X<vertex) (bot : ∀ n, floorY<ys n) (top : ∀ n, ys n<roof X)
    (step : ∀ n, 2*(roof X-ys (n+1))<roof X-ys n) {S : Set Pt} {H : Pt → ℝ}
    (kept : HorizonSeamMass.witness ⊆ S) (j : WeakOn S H)
    (old_cap : ∀ o ∈ HorizonSeamMass.oldWitness, H o ≤ B)
    (pos : 0<eps) (gap : ∀ n, B+eps ≤ H (lift (X,ys n) 0 0)) :
    ∃ n, lift (X,ys n) 1 0 ∉ S := by
  by_contra! ten
  apply cannot_halve (fun n => H (lift (X,ys n) 0 0)-B) pos
  · intro n; linarith only [gap n]
  · intro n
    exact arbitrary_vertical_step lo hi (bot n) (top n) (bot (n+1)) (top (n+1))
      (step n) kept j old_cap (ten n)

/-- With the original squared-chord condition and strictly separated
x coordinates, even a zero tier gap is impossible on the whole sequence. -/
theorem alternating_chord {B d : ℝ} (xs ys : ℕ → ℝ)
    (inside : ∀ n, 3/5≤xs n ∧ xs n≤7/10 ∧ floorY<ys n ∧ ys n<roof (xs n))
    (separate : ∀ n, d≤(xs (n+1)-xs n)^2) (dpos : 0<d)
    (step : ∀ n, 2*(roof (xs (n+1))-ys (n+1))<roof (xs n)-ys n)
    {S : Set Pt} {H : Pt → ℝ} (kept : HorizonSeamMass.witness ⊆ S)
    (chord : ∀ x∈S, ∀ y∈S, ∀ z∈S, ModRow x y z →
      2*H y + RefinedTileHeight.chord x z ≤ H x+H z)
    (old_cap : ∀ o ∈ HorizonSeamMass.oldWitness, H o ≤ B)
    (order : ∀ n, B≤H (lift (xs n,ys n) 0 0)) :
    ∃ n, lift (xs n,ys n) 1 0 ∉ S := by
  by_contra! ten
  have weak : WeakOn S H := by
    intro x kx y ky z kz r
    have hp : 0≤RefinedTileHeight.chord x z := by unfold RefinedTileHeight.chord; positivity
    linarith only [hp,chord x kx y ky z kz r]
  apply cannot_halve (fun n => H (lift (xs n,ys n) 0 0)-B+d) dpos
  · intro n; linarith only [order n]
  · intro n
    obtain ⟨xlo,xhi,ylo,yhi⟩ := inside n
    obtain ⟨wlo,whi,zlo,zhi⟩ := inside (n+1)
    have lo : 1/2<xs n := by linarith
    have hi : xs n<vertex := by dsimp [vertex]; linarith
    have wl : 1/2<xs (n+1) := by linarith
    have wh : xs (n+1)<vertex := by dsimp [vertex]; linarith
    have ceiling : xs (n+1)+(1-xs n)/2+roof (xs (n+1))<41/38 := by dsimp [roof]; linarith
    have ho := general_old ylo zhi (step n)
      (by linarith) (by linarith) (by linarith) ceiling
    let o : Pt := (xs (n+1)+(1-xs n)/2,ys (n+1)-ys n/2)
    let en : Pt := (xs n,ys n)
    let mid : Pt := (xs (n+1),ys (n+1))
    have row : ModRow o (lift mid 0 0) (lift en 1 0) := by
      refine ⟨1,0,?_,?_⟩ <;> norm_num [o,mid,en,lift] <;> ring
    have eq := tie weak _ (kept (Or.inr (zero_site lo hi ylo yhi))) (ten n)
    have hr := chord _ (kept (Or.inl ho)) _ (kept (Or.inr (zero_site wl wh zlo zhi))) _ (ten n) row
    rw [←eq] at hr
    have hc : d≤RefinedTileHeight.chord o (lift en 1 0) := by
      norm_num [RefinedTileHeight.chord,o,en,lift]
      rw [show xs (n+1)+(1-xs n)/2-(xs n+1)/2=xs (n+1)-xs n by ring]
      linarith only [separate n,sq_nonneg (ys (n+1)-ys n/2-ys n/2)]
    change 2*H (lift mid 0 0)+RefinedTileHeight.chord o (lift en 1 0) ≤ H o+H (lift en 0 0) at hr
    change 2*(H (lift mid 0 0)-B+d)≤H (lift en 0 0)-B+d
    have oc : H o≤B := old_cap _ ho
    linarith only [hr,hc,oc]

#print axioms orbit_contraction
#print axioms orbit_has_hole
#print axioms arbitrary_vertical_step
#print axioms no_halving_sequence
#print axioms alternating_chord
end
end HorizonTierOrbit
