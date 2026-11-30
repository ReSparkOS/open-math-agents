import FlatZeroTriangle
import DyadicInteriorExclusion
import OrderedHeightRows

/-! A point below the flat-wall zero envelope is incompatible with an ordered
old/new height. No regularity of the hypothetical height is assumed. -/
namespace FlatZeroOrderedHeight
open FlatCornerGeometry
open FlatCornerTile (tile scorePatch roof)
open FlatZeroReturnPaths (base top pole Leg cost child quarter bottom)
open DyadicHeightBarrier (blend)
open OrderedHeightRows (pays)
open RefinedTileHeight (chord)
open Filter
open scoped Topology
noncomputable section

def odd (r : Pt) : Pt := lift (base r) 1 0

theorem odd_mem {S : Set Pt} (kept : {p | tile scorePatch p} ⊆ S)
    {r : Pt} (hr : strip (base r)) : odd r ∈ S :=
  kept (Or.inr ⟨base r,1,0,⟨hr,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩)

private theorem drops {S : Set Pt} {H : Pt → ℝ} (rows : pays S H)
    (kept : {p | tile scorePatch p} ⊆ S)
    (order : ∀ p, P p → ∀ r, strip (base r) → H p ≤ H (odd r))
    {x : ℝ} (xx : 0≤cost x) {i : ℤ} {e r : Pt} (movement : Leg x i e r)
    (he : lift (base e) i 0 ∈ S) : H (odd r)<H (lift (base e) i 0) := by
  obtain ⟨p,po,rs,row,sep⟩ := movement
  apply OrderedHeightRows.ordered_drop rows (kept (Or.inl po)) (odd_mem kept rs) he row (order p po r rs)
  rintro rfl
  simp only [sub_self,abs_zero] at sep
  linarith

theorem impossible {S : Set Pt} {H : Pt → ℝ} (rows : pays S H)
    (kept : {p | tile scorePatch p}⊆S)
    (order : ∀ p, P p → ∀ r, strip (base r) → H p ≤ H (odd r))
    {x y : ℝ} (hq : strip (base (x,y))) (ha : 7*x<6*pole)
    (low : y*(pole-x/2)<roof (x/2)*(pole-x)) : lift (base (x,y)) 0 0 ∉ S := by
  intro inserted
  obtain ⟨t,tp,ta,tn,te,hu,hw,hb,α,β,γ,hα,hβ,hγ,sum,combine⟩ :=
    FlatZeroTriangle.bracket hq ha low
  obtain ⟨first,second,third,fourth,_⟩ := FlatZeroReturnPaths.five_returns hq tp ta tn te
  have cp : 0≤cost x := by unfold cost; exact le_min (by linarith only [tp,ta]) (by norm_num)
  have tie := OrderedHeightRows.tag_tie rows inserted (odd_mem kept hq)
  change H (lift (base (x,y)) 0 0)=H (odd (x,y)) at tie
  have U := (drops rows kept order cp first inserted).trans_eq tie
  have W := (drops rows kept order cp third (odd_mem kept second.choose_spec.2.1)).trans
    ((drops rows kept order cp second (odd_mem kept first.choose_spec.2.1)).trans U)
  have E := (drops rows kept order cp fourth inserted).trans_eq tie
  let T := FlatZeroTriangle.chart (top x t)
  have closed (p : Pt) (hp : p∈T) (q : Pt) (hq' : q∈T) : blend p q (1/2)∈T := by
    have inside := FlatZeroTriangle.convex_chart (top x t) hp hq'
      (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (by norm_num)
    convert inside using 1
    ext <;> simp [blend] <;> ring <;> simp
  have domain (r : Pt) (hr : r∈T) := odd_mem kept (FlatZeroTriangle.chart_inside _ r hr)
  have midpoint (p : Pt) (hp : p∈T) (q : Pt) (hh : q∈T) :
      2*H (odd (blend p q (1/2)))≤H (odd p)+H (odd q) := by
    have row : ModRow (odd p) (odd (blend p q (1/2))) (odd q) := by
      refine ⟨0,0,?_,?_⟩ <;> simp [odd,base,lift,RefinedRowGeometry.lift,blend] <;> ring
    have pay := rows _ (domain p hp) _ (domain _ (closed p hp q hh)) _ (domain q hh) row
    have nn : 0≤chord (odd p) (odd q) := by unfold chord; positivity
    linarith only [pay,nn]
  have near : {p | p∈T ∧ H (odd p)<H (odd (x,y))} ∈ 𝓝 (bottom x t) := by
    filter_upwards [(FlatZeroTriangle.isOpen_chart _).mem_nhds hb,
      FlatZeroReturnPaths.last_neighborhood hq tp ta tn te] with r hr mv
    exact ⟨hr,(drops rows kept order cp mv (odd_mem kept fourth.choose_spec.2.1)).trans E⟩
  have fail := DyadicInteriorExclusion.strict_barycentric (fun r => H (odd r))
    closed midpoint hu hw U W near sum hα hβ hγ combine
  exact (lt_irrefl _ fail)

#print axioms impossible
end
end FlatZeroOrderedHeight

