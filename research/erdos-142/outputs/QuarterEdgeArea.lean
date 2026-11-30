import QuarterEdgeTile
import PlanarTileIntegerBound
import ShiftedCutConstant
import RefinedTileArea

/-! A finite positively trimmed polygon witness for the quarter-edge construction. -/
namespace QuarterEdgeArea
open Set MeasureTheory QuarterEdgeGeometry QuarterEdgeTile
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered covered_measurable total inner_volume from RefinedTileArea
noncomputable section

def trim : ℝ := 1/100000000
def finiteTile (p : Pt) : Prop := tile trim trim (scorePatch trim trim) p

private def strips : List Strip := [
  Strip.mk (1/2) (5/8) (-1) (5/8) (-1) (9/8),
  Strip.mk (5/8) (1) (0) (0) (-1) (9/8),
  Strip.mk (62500001/100000000) (3/4) (-1) (112500001/100000000) (0) (1/2),
  Strip.mk (3/4) (1) (-1) (112500001/100000000) (-1) (5/4),
  Strip.mk (25000001/100000000) (3/8) (-2) (150000001/100000000) (-1) (5/4),
  Strip.mk (3/8) (1/2) (-1) (112500001/100000000) (-1) (5/4),
  Strip.mk (1875000019/2500000000) (619/800) (-1) (250000001/200000000) (-13/38) (115/152),
  Strip.mk (619/800) (1) (-1) (250000001/200000000) (-1) (81/64),
  Strip.mk (49/64) (7/8) (-1) (81/64) (0) (1/2),
  Strip.mk (7/8) (1) (-1) (81/64) (-1) (11/8),
  Strip.mk (7/8) (29/32) (-1) (11/8) (0) (1/2),
  Strip.mk (29/32) (15/16) (-1) (11/8) (-2) (37/16),
  Strip.mk (625000019/2500000000) (219/800) (-1) (250000001/200000000) (-13/38) (165/152),
  Strip.mk (219/800) (1/2) (-1) (250000001/200000000) (-1) (81/64),
  Strip.mk (17/64) (3/8) (-1) (81/64) (0) (1),
  Strip.mk (3/8) (1/2) (-1) (81/64) (-1) (11/8),
  Strip.mk (3/8) (13/32) (-1) (11/8) (0) (1),
  Strip.mk (13/32) (7/16) (-1) (11/8) (-2) (29/16),
  Strip.mk (47/96) (2836257/5673130) (-14894183/20000000) (149473687/200000000) (-1) (7/8),
  Strip.mk (23/48) (47/96) (-73361083/100000000) (148387099/200000000) (-1) (7/8),
  Strip.mk (15/32) (23/48) (-36088637/50000000) (589011/800000) (-1) (7/8),
  Strip.mk (11/24) (15/32) (-17728191/25000000) (73033709/100000000) (-1) (7/8),
  Strip.mk (43/96) (11/24) (-4347503/6250000) (36206897/50000000) (-1) (7/8),
  Strip.mk (7/16) (43/96) (-8513841/12500000) (28705883/40000000) (-1) (7/8),
  Strip.mk (41/96) (7/16) (-66555379/100000000) (142168677/200000000) (-2) (21/16),
  Strip.mk (5/12) (41/96) (-64883403/100000000) (17592593/25000000) (-2) (21/16),
  Strip.mk (13/32) (5/12) (-1577071/2500000) (139240509/200000000) (-2) (21/16),
  Strip.mk (19/48) (13/32) (-191063/312500) (137662341/200000000) (0) (1/2),
  Strip.mk (37/96) (19/48) (-59040001/100000000) (136000003/200000000) (0) (1/2),
  Strip.mk (3/8) (37/96) (-56764873/100000000) (134246579/200000000) (0) (1/2),
  Strip.mk (35/96) (3/8) (-85736959/100000000) (155985919/200000000) (0) (1/2),
  Strip.mk (17/48) (35/96) (-9877127/12500000) (151086961/200000000) (0) (1/2),
  Strip.mk (11/32) (17/48) (-71686347/100000000) (72947763/100000000) (0) (1/2),
  Strip.mk (1/3) (11/32) (-31834321/50000000) (140384619/200000000) (0) (1/2),
  Strip.mk (31/96) (1/3) (-54875287/100000000) (67261907/100000000) (0) (1/2),
  Strip.mk (14139347/45202907) (31/96) (-45202907/100000000) (64139347/100000000) (0) (1/2)]

def witness : Set Pt := covered false strips

private theorem valid : ∀ t ∈ strips, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num,by rintro x ⟨h₁,h₂⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 80000000 in
private theorem disjoint : strips.Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp (config := {maxSteps := 4000000}) [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

theorem measurable_witness : MeasurableSet witness := covered_measurable .. 

theorem volume_witness : volume witness = ENNReal.ofReal (68168724685422274879585541960747/230797771010019000000000000000000) := by
  rw [witness,inner_volume strips valid disjoint]
  norm_num [strips,total,Strip.area,← ENNReal.ofReal_add]

private theorem tangent0 {a n : ℝ} (ha : a<1/2) (h : (6250693/25000000)+(-5105817/20000000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1772856701939/170193900000000))]

private theorem tangent1 {a n : ℝ} (ha : a<1/2) (h : (782063/3125000)+(-26638917/100000000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(27748883879639/887963900000000))]

private theorem tangent2 {a n : ℝ} (ha : a<1/2) (h : (6268869/25000000)+(-13911363/50000000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(72455051411363/1391136300000000))]

private theorem tangent3 {a n : ℝ} (ha : a<1/2) (h : (12577327/50000000)+(-7271809/25000000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(53023626021809/727180900000000))]

private theorem tangent4 {a n : ℝ} (ha : a<1/2) (h : (1263377/5000000)+(-1902497/6250000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(17835912839997/190249700000000))]

private theorem tangent5 {a n : ℝ} (ha : a<1/2) (h : (25418687/100000000)+(-3986159/12500000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(45674744611159/398615900000000))]

private theorem tangent6 {a n : ℝ} (ha : a<1/2) (h : (12806649/50000000)+(-33444621/100000000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(452895958444621/3344462100000000))]

private theorem tangent7 {a n : ℝ} (ha : a<1/2) (h : (25857341/100000000)+(-35116597/100000000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(548696910116597/3511659700000000))]

private theorem tangent8 {a n : ℝ} (ha : a<1/2) (h : (26157669/100000000)+(-922929/2500000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(16343536547929/92292900000000))]

private theorem tangent9 {a n : ℝ} (ha : a<1/2) (h : (26522181/100000000)+(-121437/312500)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1201720412281/6071850000000))]

private theorem tangent10 {a n : ℝ} (ha : a<1/2) (h : (13480001/50000000)+(-40959999/100000000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(298666688653333/1365333300000000))]

private theorem tangent11 {a n : ℝ} (ha : a<1/2) (h : (13740853/50000000)+(-43235127/100000000)*a<n) :
    (1+trim)*(1/4)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(79680128325779/332577900000000))]

private theorem tangent12 {a n : ℝ} (ha : a<1/2) (h : (31639/156250)+(-14263041/100000000)*a<n) :
    (1+trim)*(1/8+a/2)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(5951200253526083/22852608400000000))]

private theorem tangent13 {a n : ℝ} (ha : a<1/2) (h : (4413989/20000000)+(-2622873/12500000)*a<n) :
    (1+trim)*(1/8+a/2)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(6805293066965969/24196597000000000))]

private theorem tangent14 {a n : ℝ} (ha : a<1/2) (h : (24209179/100000000)+(-28313653/100000000)*a<n) :
    (1+trim)*(1/8+a/2)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(7752283381627307/25662730800000000))]

private theorem tangent15 {a n : ℝ} (ha : a<1/2) (h : (26715977/100000000)+(-18165679/50000000)*a<n) :
    (1+trim)*(1/8+a/2)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(8804733697662717/27266271800000000))]

private theorem tangent16 {a n : ℝ} (ha : a<1/2) (h : (29648527/100000000)+(-45124713/100000000)*a<n) :
    (1+trim)*(1/8+a/2)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(9977324215249427/29024942800000000))]

private theorem tangent17 {a n : ℝ} (ha : a<1/2) (h : (33075787/100000000)+(-54797093/100000000)*a<n) :
    (1+trim)*(1/8+a/2)*(1/2+trim-a)<n*(1/2+trim-a/2) := by
  have den : 0<1/2+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(11287288234594187/30959418800000000))]

private theorem compare_factors {a : ℝ} (ha : a<1/2) :
    ((1+trim)*(1/8+a/2)*(1/2+trim-a) ≤ (1+trim)*(1/4)*(1/2+trim-a) ↔ a≤1/4) := by
  have h₁ : 0<1+trim := by norm_num [trim]
  have h₂ : 0<1/2+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ h₂,mul_le_mul_iff_right₀ h₁]
  constructor <;> intro h <;> linarith

private theorem compare_reverse {a : ℝ} (ha : a<1/2) :
    ((1+trim)*(1/4)*(1/2+trim-a) ≤ (1+trim)*(1/8+a/2)*(1/2+trim-a) ↔ 1/4≤a) := by
  have h₁ : 0<1+trim := by norm_num [trim]
  have h₂ : 0<1/2+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ h₂,mul_le_mul_iff_right₀ h₁]
  constructor <;> intro h <;> linarith

private theorem from_zero {p : Pt} (hw : unitOpen (2*p.1,2*p.2))
    (lo : 1/32<2*p.1+2*p.2-3/2) (hi : 2*p.1+2*p.2-3/2<5/16)
    (roof : 2*p.1+2*p.2-3/2<1/4 ∨ 2*p.1+2*p.2-3/2<1/4+(1-2*p.1)-1/8)
    (patch : scorePatch trim trim (2*p.1,2*p.2)) : finiteTile p := by
  right
  refine ⟨(2*p.1,2*p.2),0,0,⟨⟨hw,?_,hi,Or.inl lo,roof⟩,Or.inr (Or.inr ⟨rfl,rfl,patch⟩)⟩,?_⟩
  · dsimp [n,trim]; linarith
  · ext <;> simp [lift,RefinedRowGeometry.lift]

set_option maxHeartbeats 20000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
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
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inr ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_,Or.inr ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent0 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent1 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent2 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent3 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent4 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · left; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent5 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent6 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent7 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent8 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent9 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent10 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent11 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent12 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent13 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent14 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent15 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent16 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · right; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent17 (a:=1-2*p.1) (n:=2*p.1+2*p.2-3/2) hA (by linarith)
      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩

def area : ℝ := 68168724685422274879585541960747/230797771010019000000000000000000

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
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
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
end QuarterEdgeArea
