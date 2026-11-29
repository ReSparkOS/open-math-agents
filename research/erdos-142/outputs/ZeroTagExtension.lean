import SevenTileHeight

/-! Every additional zero-tag point pays the same two-score return inequality.
Only the endpoint of a mixed row needs a new estimate. -/
namespace ZeroTagExtension
open RefinedRowGeometry
open SevenRowGeometry (Q7)
open SevenTileHeight (height newHeight tileRank)
open RefinedTileHeight (chord energy baseCoord basePoint offset floorR floor_pos)
open private middle_tag carry01 from SevenRowGeometry
open private base_coord_lift new_bounds energy_bounds rank_bounds floor_paid scale_nonneg
  all_new reverse_row sq_one from SevenTileHeight
noncomputable section

def carrier (w : Pt) := Q7 w 1 0
def admits (E : Pt → Prop) (w : Pt) (i j : ℤ) :=
  Q7 w i j ∨ (i=0 ∧ j=0 ∧ E w ∧ carrier w)
def tile (E : Pt → Prop) (p : Pt) :=
  P p ∨ ∃ w i j, admits E w i j ∧ p=lift w i j
def safe (E : Pt → Prop) := ∀ e m : Pt, E e → carrier e → carrier m →
  2*a m ≤ a e → (5/2)*tileRank m ≤ tileRank e

private theorem proxy {E w i j} (h : admits E w i j) : carrier w := by
  rcases h with h | h
  · exact ⟨h.1,h.2.1,h.2.2.1,Or.inl ⟨rfl,rfl⟩⟩
  · exact h.2.2.2

private theorem tag {E w i j} (h : admits E w i j) :
    (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) := by
  rcases h with h | ⟨rfl,rfl,_,_⟩
  · exact SevenRowGeometry.tags h
  · norm_num

theorem physical_unit {E p} (h : tile E p) : unitOpen p := by
  rcases h with hp | ⟨w,i,j,h,rfl⟩
  · exact hp.1
  · rcases h with h | ⟨rfl,rfl,_,g⟩
    · exact SevenRowGeometry.physical_unit h
    · obtain ⟨a,b,c,d⟩ := g.1
      simp only [unitOpen,lift,Int.cast_zero,add_zero]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem lift_height {E w i j} (h : admits E w i j) (old : Pt → ℝ) (M : ℝ) :
    height old M (lift w i j) = newHeight M w := by
  have out : ¬ P (lift w i j) := by
    intro hp
    apply SevenRowGeometry.no_old_pair hp hp (proxy h)
    apply middle_tag (i:=i) (j:=j)
    exact ⟨0,0,by push_cast; ring,by push_cast; ring⟩
  have b := (proxy h).1
  have f := base_coord_lift w.1 i ⟨b.1,b.2.1⟩ (tag h).1
  have s := base_coord_lift w.2 j b.2.2 (tag h).2
  unfold height
  rw [if_neg out]
  change newHeight M (RefinedTileHeight.baseCoord ((w.1+i)/2),RefinedTileHeight.baseCoord ((w.2+j)/2)) = _
  exact congrArg (newHeight M) (Prod.ext f s)

theorem bounded {E : Pt → Prop} {old : Pt → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ p, P p → 0 ≤ old p ∧ old p ≤ M) :
    ∃ B : ℝ, ∀ p, tile E p → 0 ≤ height old M p ∧ height old M p ≤ B := by
  obtain ⟨B,hB⟩ := SevenTileHeight.bounded hM hb
  refine ⟨B,?_⟩
  rintro p (hp | ⟨w,i,j,h,rfl⟩)
  · exact hB _ (Or.inl hp)
  · have hc := proxy h
    have bound := hB _ (Or.inr ⟨w,1,0,hc,rfl⟩)
    rwa [SevenTileHeight.height_new old M hc,←lift_height h old M] at bound

private theorem half_return {p e m : Pt} {u v : ℤ} (hp : P p) (he : carrier e)
    (hm : carrier m) (row : ModRow p (lift m u v) (lift e 0 0)) : 2*a m ≤ a e := by
  obtain ⟨k,l,hx,hy⟩ := row
  have first : p.1+e.1/2=m.1+(u+k : ℤ) := by simp only [lift] at hx; push_cast; linarith
  have second : p.2+e.2/2=m.2+(v+l : ℤ) := by simp only [lift] at hy; push_cast; linarith
  have be := SevenRowGeometry.box he
  have bm := SevenRowGeometry.box hm
  have k1 := carry01 ⟨hp.1.1,hp.1.2.1⟩ ⟨by linarith [be.1],by linarith [be.2.1]⟩
    ⟨hm.1.1,hm.1.2.1⟩ first
  have k2 := carry01 hp.1.2.2 ⟨by linarith [be.2.2.1],by linarith [be.2.2.2]⟩ hm.1.2.2 second
  have z1 : u+k=0 := k1.resolve_right (by
    intro h; rw [h,Int.cast_one] at first; linarith [hp.1.2.1,be.2.1,bm.1])
  have z2 : v+l=0 := k2.resolve_right (by
    intro h; rw [h,Int.cast_one] at second; linarith [hp.1.2.2.2,be.2.2.2,bm.2.2.1])
  rw [z1,Int.cast_zero] at first
  rw [z2,Int.cast_zero] at second
  have high := hm.2.2.1
  have low := he.2.1
  unfold n at high low
  have ps : p.1+p.2 < 7/6 := by linarith
  have px : 1/2<p.1 := by
    rcases hp.2.2 with h | h | h
    · exact h.1
    · linarith [h.2.2]
    · linarith [h.2.2.1]
  unfold a
  linarith

private theorem mixed_gain {E : Pt → Prop} (hs : safe E) {M : ℝ} (hM : 0 ≤ M)
    {p e m : Pt} {i j u v : ℤ} (hp : P p) (he : admits E e i j)
    (hm : admits E m u v) (row : ModRow p (lift m u v) (lift e i j)) :
    3 ≤ newHeight M e-2*newHeight M m := by
  have ep := proxy he
  have mp := proxy hm
  have relation : (5/2)*tileRank m ≤ tileRank e := by
    rcases he with old | ⟨rfl,rfl,g,_⟩
    · exact SevenScoreReturns.mixed _ _ _ _ (SevenRowGeometry.parameters old)
        (SevenRowGeometry.parameters mp) (SevenRowGeometry.mixed_cases hp old mp (middle_tag row))
    · exact hs e m g ep mp (half_return hp ep mp row)
  have margin : floorR/2 ≤ tileRank e-2*tileRank m := by linarith only [relation,(rank_bounds mp).1]
  have scaled := mul_le_mul_of_nonneg_left margin (scale_nonneg hM)
  rw [floor_paid] at scaled
  unfold newHeight
  linarith only [scaled,(energy_bounds ep).1,(energy_bounds mp).2]

private theorem three_new {E : Pt → Prop} {x y z : Pt} {i j k l s t : ℤ} {M : ℝ}
    (hM : 0 ≤ M) (hx : admits E x i j) (hy : admits E y k l) (hz : admits E z s t)
    (row : ModRow (lift x i j) (lift y k l) (lift z s t)) :
    chord (lift x i j) (lift z s t) ≤ newHeight M x+newHeight M z-2*newHeight M y := by
  obtain ⟨o,p,h₁,h₂⟩ := row
  have bx := SevenRowGeometry.box (proxy hx)
  have bY := SevenRowGeometry.box (proxy hy)
  have bz := SevenRowGeometry.box (proxy hz)
  have xx := NarrowLayerGluing.lift_coordinate x.1 y.1 z.1 (1/2+1/60000) 1 i k s o
    (tag hx).1.1 (tag hx).1.2 (tag hz).1.1 (tag hz).1.2 ⟨bx.1.le,bx.2.1.le⟩
    ⟨bY.1.le,bY.2.1.le⟩ ⟨bz.1.le,bz.2.1.le⟩ (by norm_num) (by simp only [lift] at h₁; linarith)
  have yy := NarrowLayerGluing.lift_coordinate x.2 y.2 z.2 (1/2+1/60000) 1 j l t p
    (tag hx).2.1 (tag hx).2.2 (tag hz).2.1 (tag hz).2.2 ⟨bx.2.2.1.le,bx.2.2.2.le⟩
    ⟨bY.2.2.1.le,bY.2.2.2.le⟩ ⟨bz.2.2.1.le,bz.2.2.2.le⟩ (by norm_num) (by simp only [lift] at h₂; linarith)
  obtain ⟨ex,rfl,_⟩ := xx
  obtain ⟨ey,rfl,_⟩ := yy
  have rr : ModRow (lift x 1 0) (lift y 1 0) (lift z 1 0) := by
    refine ⟨0,0,?_,?_⟩ <;> simp only [lift,Int.cast_zero,Int.cast_one] <;> linarith
  have g := all_new hM (proxy hx) (proxy hy) (proxy hz) rr
  convert g using 1
  unfold chord lift
  dsimp
  ring

theorem gain {E : Pt → Prop} (hs : safe E) {old : Pt → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ p, P p → 0 ≤ old p ∧ old p ≤ M)
    (ho : ∀ {x y z}, P x → P y → P z → ModRow x y z → chord x z ≤ old x+old z-2*old y)
    {x y z : Pt} (hx : tile E x) (hy : tile E y) (hz : tile E z) (r : ModRow x y z) :
    chord x z ≤ height old M x+height old M z-2*height old M y := by
  have bx := physical_unit hx
  have bz := physical_unit hz
  have diam : chord x z ≤ 2 := by
    unfold chord
    linarith only [sq_one (show -1≤x.1-z.1 by linarith [bx.1,bz.2.1])
      (show x.1-z.1≤1 by linarith [bx.2.1,bz.1]),
      sq_one (show -1≤x.2-z.2 by linarith [bx.2.2.1,bz.2.2.2])
      (show x.2-z.2≤1 by linarith [bx.2.2.2,bz.2.2.1])]
  have bounds := (bounded (E:=E) hM hb).choose_spec
  rcases hy with yo | ⟨m,u,v,hm,rfl⟩
  · rw [SevenTileHeight.height_old old M yo]
    rcases hx with xo | ⟨w,i,j,hw,rfl⟩
    · rw [SevenTileHeight.height_old old M xo]
      rcases hz with zo | ⟨e,i,j,he,rfl⟩
      · rw [SevenTileHeight.height_old old M zo]; exact ho xo yo zo r
      · rw [lift_height he]
        have b := (new_bounds hM (proxy he)).1
        unfold offset at b
        linarith only [diam,b,(hb _ xo).1,(hb _ yo).2]
    · rw [lift_height hw]
      have b := (new_bounds hM (proxy hw)).1
      unfold offset at b
      linarith only [diam,b,(bounds _ hz).1,(hb _ yo).2]
  · rw [lift_height hm]
    rcases hx with xo | ⟨w,i,j,hw,rfl⟩
    · rw [SevenTileHeight.height_old old M xo]
      rcases hz with zo | ⟨e,i,j,he,rfl⟩
      · exact False.elim (SevenRowGeometry.no_old_pair xo zo (proxy hm) (middle_tag r))
      · rw [lift_height he]
        linarith only [diam,mixed_gain hs hM xo he hm r,(hb _ xo).1]
    · rw [lift_height hw]
      rcases hz with zo | ⟨e,s,t,he,rfl⟩
      · rw [SevenTileHeight.height_old old M zo]
        linarith only [diam,mixed_gain hs hM zo hw hm (reverse_row r),(hb _ zo).1]
      · rw [lift_height he]
        exact three_new hM hw hm he r

#print axioms gain
end
end ZeroTagExtension
