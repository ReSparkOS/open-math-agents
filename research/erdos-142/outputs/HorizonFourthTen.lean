import HorizonSeamHeadline

/-! Every proposed fourth (10) sheet point admits a mixed return to a
strictly higher perspective on the actual finite Horizon window. -/
namespace HorizonFourthTen
open RefinedRowGeometry (Pt lift ModRow unitOpen)
open HorizonSeamFrame (Base level den)
open RationalTrapezoidMass
open private unit_energy from TopPatchTransfer
noncomputable section

private def vtx : ℝ := 197089060000057/257640000000000

private theorem choose_middle {X Y : ℝ} (h : Base (X,Y)) :
    ∃ x y : ℝ, 1/2<x ∧ x<vtx ∧ x<X ∧ Y<y ∧
      y<(13/50)*(1+x-2*(191/300)) ∧
      (13/50)*(x+(1-X)/2-191/300)<y-Y/2 := by
  rcases h with ⟨hX,hC,hY,hT⟩
  norm_num [HorizonSeamFrame.b,HorizonSeamFrame.t,HorizonSeamFrame.c] at hX hC hY hT
  let l := Y*(50/13)+2*(191/300)-1
  have h1 : (1/2:ℝ)<vtx := by norm_num [vtx]
  have h2 : l<X := by dsimp [l]; linarith
  have h3 : l<vtx := by
    dsimp [l,vtx]
    linarith
  obtain ⟨x,hxl,hxr⟩ := exists_between
    (max_lt (lt_min hX h1) (lt_min h2 h3) : max (1/2) l < min X vtx)
  have lo := (max_lt_iff.mp hxl)
  have hi := (lt_min_iff.mp hxr)
  have yt : Y < (13/50)*(1+x-2*(191/300)) := by dsimp [l] at lo; linarith
  have yt' : (13/50)*(x+(1-X)/2-191/300)+Y/2 < (13/50)*(1+x-2*(191/300)) := by linarith
  obtain ⟨y,hyl,hyh⟩ := exists_between (max_lt yt yt')
  have yl := max_lt_iff.mp hyl
  exact ⟨x,y,lo.1,hi.2,hi.1,yl.1,hyh,by linarith only [yl.2]⟩

/-- An actual old endpoint and an occupied 00 midpoint dominate the proposed
10 endpoint coordinatewise, with the denominator strictly smaller. -/
theorem dominating_return (e : Pt) (he : Base e) :
    ∃ m o : Pt, Base m ∧ lift m 0 0 ∈ HorizonSeamMass.newWitness ∧
      o ∈ HorizonSeamMass.oldWitness ∧ ModRow o (lift m 0 0) (lift e 1 0) ∧
      m.1<e.1 ∧ e.2<m.2 := by
  rcases e with ⟨X,Y⟩
  obtain ⟨x,y,lo,hi,xx,yy,top,wall⟩ := choose_middle he
  rcases he with ⟨hX,hC,hY,hT⟩
  norm_num [HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t] at hX hC hY hT
  dsimp [vtx] at hi
  let o : Pt := (x+(1-X)/2,y-Y/2)
  refine ⟨(x,y),o,?_,?_,?_,?_,xx,yy⟩
  · norm_num [Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]
    exact ⟨lo,by linarith,by linarith,by linarith⟩
  · apply mem_window_iff.mpr
    refine ⟨HorizonSeamMass.cells[0],List.getElem_mem ..,?_⟩
    norm_num [HorizonSeamMass.cells,Cell.contains,lift]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · refine ⟨Or.inl (Or.inl ?_),wall⟩
    apply mem_window_iff.mpr
    refine ⟨HorizonCornerBase.cells[2],List.getElem_mem ..,?_⟩
    norm_num [HorizonCornerBase.cells,Cell.contains,o]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · refine ⟨1,0,?_,?_⟩ <;> norm_num [o,lift] <;> ring

private theorem level_increasing {e m : Pt} (he : Base e) (hm : Base m)
    (hx : m.1<e.1) (hy : e.2<m.2) : level e < level m := by
  have ed : 0<den e := (by norm_num : (0:ℝ)<33/100).trans_le (HorizonSeamFrame.den_bounds he).1
  have md : 0<den m := (by norm_num : (0:ℝ)<33/100).trans_le (HorizonSeamFrame.den_bounds hm).1
  have ey := (HorizonSeamFrame.base_unit he).2.2.1
  have dd : den m ≤ den e := by dsimp [den]; linarith
  have ant := SeamPerspectiveRank.denominator_antitone 9999 ey.le md dd
  refine ant.trans_lt ?_
  unfold level SeamPerspectiveRank.rank
  apply mul_lt_mul_of_pos_left _ md
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hy md) (div_nonneg ey.le md.le) (by decide)

/-- This conclusion concerns the existing power perspective and the actual
finite witness; no alternative choice of its coefficients repairs the return. -/
theorem higher_level_return (e : Pt) (he : Base e) :
    ∃ m o : Pt, Base m ∧ lift m 0 0 ∈ HorizonSeamMass.newWitness ∧
      o ∈ HorizonSeamMass.oldWitness ∧ ModRow o (lift m 0 0) (lift e 1 0) ∧
      level e < level m := by
  obtain ⟨m,o,hm,hn,ho,row,hx,hy⟩ := dominating_return e he
  exact ⟨m,o,hm,hn,ho,row,level_increasing he hm hx hy⟩

def upper (B : ℝ) (p : Pt) : ℝ :=
  TopPatchTransfer.offset B + TopPatchTransfer.scale B HorizonSeamFrame.levelFloor *
    (level p)^2 + RefinedTileHeight.energy p

theorem upper_current (B : ℝ) {u : Pt} (hu : Base u) :
    ConvexPatchTransfer.newHeight HorizonSeamHeadline.geometry B (lift u 0 0) = upper B u := by
  have base := TopPatchTransfer.basePoint_lift (i:=0) (j:=0) (HorizonSeamFrame.base_unit hu)
    (by decide) (by decide)
  change TopPatchTransfer.offset B + TopPatchTransfer.scale B HorizonSeamFrame.levelFloor *
    (level (RefinedTileHeight.basePoint (lift u 0 0)))^2 +
    RefinedTileHeight.energy (RefinedTileHeight.basePoint (lift u 0 0)) = upper B u
  rw [base]
  rfl

private theorem upper_gap {e m : Pt} (he : Base e) (hm : Base m) (ord : level e < level m)
    {a B : ℝ} (bound : a ≤ B) : a + upper B e < 2 * upper B m := by
  have pos : 0 ≤ level e := by
    have de := (HorizonSeamFrame.den_bounds he).1
    have dy := (HorizonSeamFrame.base_unit he).2.2.1
    unfold level SeamPerspectiveRank.rank
    exact mul_nonneg (by linarith) (pow_nonneg (div_nonneg dy.le (by linarith)) _)
  have sc : 0 ≤ TopPatchTransfer.scale B HorizonSeamFrame.levelFloor := by
    unfold TopPatchTransfer.scale TopPatchTransfer.offset; positivity
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos ord.le 2) sc
  have sq0 := mul_nonneg sc (sq_nonneg (level m))
  have eu := (unit_energy (HorizonSeamFrame.base_unit he)).2
  have mu := (unit_energy (HorizonSeamFrame.base_unit hm)).1
  unfold upper TopPatchTransfer.offset
  linarith only [sq,sq0,eu,mu,bound,le_max_left 0 B,le_max_right 0 B]

/-- The same mixed row strictly violates even weak Jensen for the assembled
height in base coordinates. It works for every old height with its stated cap. -/
theorem fixed_height_failure (old : Pt → ℝ) (B : ℝ)
    (cap : ∀ o ∈ HorizonSeamMass.oldWitness, old o ≤ B) (e : Pt) (he : Base e) :
    ∃ m o : Pt, lift m 0 0 ∈ HorizonSeamMass.newWitness ∧ o ∈ HorizonSeamMass.oldWitness ∧
      ModRow o (lift m 0 0) (lift e 1 0) ∧ old o + upper B e < 2 * upper B m := by
  obtain ⟨m,o,hm,hn,ho,row,ord⟩ := higher_level_return e he
  exact ⟨m,o,hn,ho,row,upper_gap he hm ord (cap o ho)⟩

private theorem zero_mem {X Y : ℝ} (he : Base (X,Y)) (nx : X≠vtx) :
    lift (X,Y) 0 0 ∈ HorizonSeamMass.newWitness := by
  rcases he with ⟨lo,cap,bot,roof⟩
  norm_num [HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t] at lo cap bot roof
  apply mem_window_iff.mpr
  rcases lt_or_gt_of_ne nx with h|h <;> dsimp [vtx] at h
  · refine ⟨HorizonSeamMass.cells[0],List.getElem_mem ..,?_⟩
    norm_num [HorizonSeamMass.cells,Cell.contains,lift]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · refine ⟨HorizonSeamMass.cells[1],List.getElem_mem ..,?_⟩
    norm_num [HorizonSeamMass.cells,Cell.contains,lift]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem avoid_cut (X : ℝ) :
    ∃ s>0, ∀ d : ℝ, 0<d → d<s → X-d≠vtx ∧ X+d≠vtx := by
  rcases lt_trichotomy X vtx with h|h|h
  · exact ⟨vtx-X,by linarith,fun d hd hs => ⟨by linarith,by linarith⟩⟩
  · exact ⟨1,by norm_num,fun d hd hs => ⟨by linarith,by linarith⟩⟩
  · exact ⟨X-vtx,by linarith,fun d hd hs => ⟨by linarith,by linarith⟩⟩

private theorem bracket {m e : Pt} (he : Base e) (mx : m.1<e.1) (my : e.2<m.2) :
    ∃ u v : Pt, Base u ∧ Base v ∧
      lift u 0 0 ∈ HorizonSeamMass.newWitness ∧ lift v 0 0 ∈ HorizonSeamMass.newWitness ∧
      ModRow (lift u 0 0) (lift e 1 0) (lift v 0 0) ∧
      m.1<u.1 ∧ u.2<m.2 ∧ m.1<v.1 ∧ v.2<m.2 := by
  rcases e with ⟨X,Y⟩
  rcases he with ⟨lo,cap,bot,roof⟩
  norm_num [HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t] at lo cap bot roof
  dsimp at mx my
  obtain ⟨s,sp,avoid⟩ := avoid_cut X
  have cp : (0:ℝ)<(62995820000019/76000000000000-X-Y/2) := by linarith
  have rp : (0:ℝ)<1+X-191/150-(50/13)*Y := by linarith
  have ap : 0<X-1/2 := by linarith
  have bp : 0<X-m.1 := by linarith
  obtain ⟨d,dp,lim⟩ := exists_between (lt_min sp (lt_min cp (lt_min rp (lt_min ap bp))))
  rcases lt_min_iff.mp lim with ⟨ds,ds'⟩
  rcases lt_min_iff.mp ds' with ⟨dc,dc'⟩
  rcases lt_min_iff.mp dc' with ⟨dr,dr'⟩
  rcases lt_min_iff.mp dr' with ⟨da,db⟩
  have hu : Base (X-d,Y) := by
    norm_num [Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]
    exact ⟨by linarith,by linarith,bot,by linarith⟩
  have hv : Base (X+d,Y) := by
    norm_num [Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]
    exact ⟨by linarith,by linarith,bot,by linarith⟩
  refine ⟨(X-d,Y),(X+d,Y),hu,hv,zero_mem hu (avoid d dp ds).1,
    zero_mem hv (avoid d dp ds).2,?_,by dsimp; linarith,my,by dsimp; linarith,my⟩
  refine ⟨-1,0,?_,?_⟩ <;> norm_num [lift] <;> ring

/-- Even assigning an arbitrary height to a single new point fails while the
current 00 heights and cap on the retained old points are maintained. -/
theorem no_extension (H : Pt → ℝ) (B : ℝ) (e : Pt) (he : Base e)
    (old_cap : ∀ o ∈ HorizonSeamMass.oldWitness, H o ≤ B)
    (current : ∀ u, Base u → lift u 0 0 ∈ HorizonSeamMass.newWitness → H (lift u 0 0) = upper B u)
    (weak : ∀ x ∈ insert (lift e 1 0) HorizonSeamMass.witness,
      ∀ y ∈ insert (lift e 1 0) HorizonSeamMass.witness,
      ∀ z ∈ insert (lift e 1 0) HorizonSeamMass.witness,
      ModRow x y z → 2*H y ≤ H x + H z) : False := by
  obtain ⟨m,o,hm,hn,ho,ro,hx,hy⟩ := dominating_return e he
  obtain ⟨u,v,hu,hv,un,vn,rw',m1,u2,m2,v2⟩ := bracket he hx hy
  have plus {p : Pt} (h : p ∈ HorizonSeamMass.newWitness) :
      p ∈ insert (lift e 1 0) HorizonSeamMass.witness := Set.mem_insert_of_mem _ (Or.inr h)
  have old' : o ∈ insert (lift e 1 0) HorizonSeamMass.witness := Set.mem_insert_of_mem _ (Or.inl ho)
  have top' : lift e 1 0 ∈ insert (lift e 1 0) HorizonSeamMass.witness := Set.mem_insert _ _
  have r1 := weak o old' _ (plus hn) _ top' ro
  have r2 := weak _ (plus un) _ top' _ (plus vn) rw'
  rw [current m hm hn] at r1
  rw [current u hu un,current v hv vn] at r2
  have g1 := upper_gap hu hm (level_increasing hu hm m1 u2) (old_cap o ho)
  have g2 := upper_gap hv hm (level_increasing hv hm m2 v2) (old_cap o ho)
  linarith only [g1,g2,r1,r2]

#print axioms dominating_return
#print axioms higher_level_return
#print axioms fixed_height_failure
#print axioms upper_current
#print axioms no_extension
end
end HorizonFourthTen
