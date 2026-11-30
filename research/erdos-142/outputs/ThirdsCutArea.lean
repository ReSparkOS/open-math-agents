import ThirdsCutTile
import PlanarTileIntegerBound
import ShiftedCutConstant
import RefinedTileArea

/-! A finite positively trimmed polygon witness for the thirds-cut construction. -/
namespace ThirdsCutArea
open Set MeasureTheory ThirdsCutGeometry ThirdsCutTile
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered covered_measurable total inner_volume from RefinedTileArea
noncomputable section

def trim : ℝ := 1/100000000
def finiteTile (p : Pt) : Prop := tile trim trim (scorePatch trim trim) p

private def strips : List Strip := [
  Strip.mk (1/2) (3/5) (-1) (3/5) (-1) (11/10),
  Strip.mk (3/5) (1) (0) (0) (-1) (11/10),
  Strip.mk (60000001/100000000) (7/10) (-1) (110000001/100000000) (0) (1/2),
  Strip.mk (7/10) (1) (-1) (110000001/100000000) (-1) (6/5),
  Strip.mk (30000001/100000000) (2/5) (-2) (150000001/100000000) (-1) (6/5),
  Strip.mk (2/5) (1/2) (-1) (110000001/100000000) (-1) (6/5),
  Strip.mk (3/4) (17/20) (-1) (240000001/200000000) (0) (1/2),
  Strip.mk (17/20) (1) (-1) (240000001/200000000) (-1) (27/20),
  Strip.mk (17/20) (9/10) (-1) (27/20) (0) (1/2),
  Strip.mk (9/10) (19/20) (-1) (27/20) (-2) (23/10),
  Strip.mk (1/4) (7/20) (-1) (240000001/200000000) (0) (1),
  Strip.mk (7/20) (1/2) (-1) (240000001/200000000) (-1) (27/20),
  Strip.mk (7/20) (2/5) (-1) (27/20) (0) (1),
  Strip.mk (2/5) (9/20) (-1) (27/20) (-2) (9/5),
  Strip.mk (49/100) (25419813/50843866) (-74578067/100000000) (144580187/200000000) (-1) (17/20),
  Strip.mk (12/25) (49/100) (-73701513/100000000) (143721239/200000000) (-1) (17/20),
  Strip.mk (47/100) (12/25) (-72778829/100000000) (71417771/100000000) (-1) (17/20),
  Strip.mk (23/50) (47/100) (-56099/78125) (35480461/50000000) (-1) (17/20),
  Strip.mk (9/20) (23/50) (-70781593/100000000) (140978819/200000000) (-1) (17/20),
  Strip.mk (11/25) (9/20) (-69699521/100000000) (140005053/200000000) (-2) (13/10),
  Strip.mk (43/100) (11/25) (-68556207/100000000) (69499521/100000000) (-2) (13/10),
  Strip.mk (21/50) (43/100) (-3367347/5000000) (137959187/200000000) (-2) (13/10),
  Strip.mk (41/100) (21/50) (-16516637/25000000) (6844189/10000000) (-2) (13/10),
  Strip.mk (2/5) (41/100) (-64709343/100000000) (27154201/40000000) (-2) (13/10),
  Strip.mk (39/100) (2/5) (-102050813/100000000) (165650447/200000000) (0) (1/2),
  Strip.mk (19/50) (39/100) (-9797003/10000000) (162467853/200000000) (0) (1/2),
  Strip.mk (37/100) (19/50) (-93628811/100000000) (159168979/200000000) (0) (1/2),
  Strip.mk (9/25) (37/100) (-89004511/100000000) (155747489/200000000) (0) (1/2),
  Strip.mk (7/20) (9/25) (-42035987/50000000) (76098299/100000000) (0) (1/2),
  Strip.mk (17/50) (7/20) (-4925199/6250000) (148509031/200000000) (0) (1/2),
  Strip.mk (33/100) (17/50) (-73166867/100000000) (5787079/8000000) (0) (1/2),
  Strip.mk (8/25) (33/100) (-6712803/10000000) (28138409/40000000) (0) (1/2),
  Strip.mk (31/100) (8/25) (-15161853/25000000) (136545221/200000000) (0) (1/2),
  Strip.mk (32226799/107361688) (31/100) (-13420211/25000000) (132226799/200000000) (0) (1/2)]

def witness : Set Pt := covered false strips

private theorem valid : ∀ t ∈ strips, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num,by rintro x ⟨h₁,h₂⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 80000000 in
private theorem disjoint : strips.Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp (config := {maxSteps := 4000000}) [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

theorem measurable_witness : MeasurableSet witness := covered_measurable .. 

theorem volume_witness : volume witness = ENNReal.ofReal (1010575185645300989548748477863/3411677048878630000000000000000) := by
  rw [witness,inner_volume strips valid disjoint]
  norm_num [strips,total,Strip.area,← ENNReal.ofReal_add]

private theorem tangent0 {a n : ℝ} (ha : a<1/2) (h : (750053/2500000)+(-25421933/100000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(25421975421933/2542193300000000))]

private theorem tangent1 {a n : ℝ} (ha : a<1/2) (h : (15009863/50000000)+(-26298487/100000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(78895516298487/2629848700000000))]

private theorem tangent2 {a n : ℝ} (ha : a<1/2) (h : (30056713/100000000)+(-27221171/100000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(136105907221171/2722117100000000))]

private theorem tangent3 {a n : ℝ} (ha : a<1/2) (h : (7528781/25000000)+(-22026/78125)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(308364059677/4405200000000))]

private theorem tangent4 {a n : ℝ} (ha : a<1/2) (h : (15098613/50000000)+(-29218407/100000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(87655239739469/973946900000000))]

private theorem tangent5 {a n : ℝ} (ha : a<1/2) (h : (7576383/25000000)+(-30300479/100000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(333305340300479/3030047900000000))]

private theorem tangent6 {a n : ℝ} (ha : a<1/2) (h : (6088567/20000000)+(-31443793/100000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(408769331443793/3144379300000000))]

private theorem tangent7 {a n : ℝ} (ha : a<1/2) (h : (30612247/100000000)+(-1632653/5000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(24489797632653/163265300000000))]

private theorem tangent8 {a n : ℝ} (ha : a<1/2) (h : (1926077/6250000)+(-8483363/25000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(144217180983363/848336300000000))]

private theorem tangent9 {a n : ℝ} (ha : a<1/2) (h : (15530831/50000000)+(-35290657/100000000)*a<n) :
    (1+trim)*(3/10)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(670522525290657/3529065700000000))]

private theorem tangent10 {a n : ℝ} (ha : a<1/2) (h : (11799817/50000000)+(2050813/100000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(32910927647187/156718700800000))]

private theorem tangent11 {a n : ℝ} (ha : a<1/2) (h : (24497823/100000000)+(-202997/10000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4693378824059941/20405994200000000))]

private theorem tangent12 {a n : ℝ} (ha : a<1/2) (h : (3192521/12500000)+(-6371189/100000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(5318559612742379/21274238000000000))]

private theorem tangent13 {a n : ℝ} (ha : a<1/2) (h : (13371489/50000000)+(-10995489/100000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(5993756621990979/22199098000000000))]

private theorem tangent14 {a n : ℝ} (ha : a<1/2) (h : (1757789/6250000)+(-7964013/50000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(6723825671856053/23185605400000000))]

private theorem tangent15 {a n : ℝ} (ha : a<1/2) (h : (29705847/100000000)+(-1324801/6250000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(7514202782393633/24239363400000000))]

private theorem tangent16 {a n : ℝ} (ha : a<1/2) (h : (7877527/25000000)+(-26833133/100000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(8370986933666267/25366626800000000))]

private theorem tangent17 {a n : ℝ} (ha : a<1/2) (h : (6712803/20000000)+(-3287197/10000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(9301038085743941/26574394200000000))]

private theorem tangent18 {a n : ℝ} (ha : a<1/2) (h : (35897809/100000000)+(-9838147/25000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1145787962078353/3096724200000000))]

private theorem tangent19 {a n : ℝ} (ha : a<1/2) (h : (7709191/20000000)+(-11579789/25000000)*a<n) :
    (1+trim)*(1/5+a/2)*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(11412894432638313/29263831400000000))]

private theorem compare_factors {a : ℝ} (ha : a<1/2) :
    ((1+trim)*(1/5+a/2)*(3/5+trim-a) ≤ (1+trim)*(3/10)*(3/5+trim-a) ↔ a≤1/5) := by
  have h₁ : 0<1+trim := by norm_num [trim]
  have h₂ : 0<3/5+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ h₂,mul_le_mul_iff_right₀ h₁]
  constructor <;> intro h <;> linarith

private theorem compare_reverse {a : ℝ} (ha : a<1/2) :
    ((1+trim)*(3/10)*(3/5+trim-a) ≤ (1+trim)*(1/5+a/2)*(3/5+trim-a) ↔ 1/5≤a) := by
  have h₁ : 0<1+trim := by norm_num [trim]
  have h₂ : 0<3/5+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ h₂,mul_le_mul_iff_right₀ h₁]
  constructor <;> intro h <;> linarith

private theorem from_zero {p : Pt} (hw : unitOpen (2*p.1,2*p.2))
    (lo : trim<2*p.1+2*p.2-7/5) (hi : 2*p.1+2*p.2-7/5<2/5) (leftSlab : 1-2*p.1<1/2)
    (roof : 2*p.1+2*p.2-7/5<3/10 ∨ 2*p.1+2*p.2-7/5<3/10+(1-2*p.1)-1/10)
    (patch : scorePatch trim trim (2*p.1,2*p.2)) : finiteTile p := by
  right
  refine ⟨(2*p.1,2*p.2),0,0,⟨⟨hw,lo,hi,leftSlab,roof⟩,Or.inr (Or.inr ⟨rfl,rfl,patch⟩)⟩,?_⟩
  ext <;> simp [lift,RefinedRowGeometry.lift]

set_option maxHeartbeats 20000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent0 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent1 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent2 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent3 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent4 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent5 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent6 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent7 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent8 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent9 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent10 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent11 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent12 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent13 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent14 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent15 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent16 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent17 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent18 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent19 (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩

def area : ℝ := 1010575185645300989548748477863/3411677048878630000000000000000

theorem improves_shifted_cut : SevenCoefficient.coefficient area <
    SevenCoefficient.coefficient ShiftedCutConstant.theta := by
  apply SevenCoefficient.coefficient_lt_of_area_gt ShiftedCutConstant.theta_pos
    _ (by norm_num [area])
  have := ShiftedCutConstant.theta_bounds.2
  norm_num [area] at *
  linarith

theorem integer_lower_bound (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient area+ε)*
      Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨_,H,B,hH,hb,hg⟩ := admissible_scorePatch (ε:=trim) (η:=trim) (u:=trim) (t:=trim)
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
  apply PlanarTileIntegerBound.eventual_lower_bound (T:=fun p => p∈witness) (h:=H) (B:=B)
    measurable_witness (fun p hp => tile_unit _ (witness_subset hp)) hH
    (fun p hp => hb p (witness_subset hp))
    (fun x y z hx hy hz => hg x y z (witness_subset hx) (witness_subset hy) (witness_subset hz))
    (by norm_num [area]) (by norm_num [area]) ?_ ε hε
  change area ≤ volume.real witness
  rw [measureReal_def,volume_witness,ENNReal.toReal_ofReal (by norm_num)]
  rfl

#print axioms volume_witness
#print axioms improves_shifted_cut
#print axioms integer_lower_bound
end
end ThirdsCutArea
