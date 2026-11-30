import RidgePoleTradeGeometry
import FlatZeroFloorGap

namespace RidgePoleTrade
open HorizonRidgeParameters Set MeasureTheory
open HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt lift)
open private band volume_band from FlatZeroFloorGap
noncomputable section

def threshold (f : Data) (s a : ℝ) :=
  (1+f.e+s)*f.roof (a/2)*(pole f s-a)/(f.C-a/2)
def physicalFloor (f : Data) (x : ℝ) := (1-f.L+(1-2*x)+threshold f 0 (1-2*x))/2

theorem measurable_floor (f : Data) : Measurable (physicalFloor f) := by
  unfold physicalFloor threshold Data.roof Data.shoulder
  fun_prop

theorem threshold_change {f : Data} {s : ℝ} (sl : 0≤s) (sh : s≤1/16)
    {w : Pt} (hw : f.strip w) : threshold f s (Data.a w)≤threshold f 0 (Data.a w)+(4/3)*s := by
  let a := Data.a w
  obtain ⟨_,_,al,ah,_⟩ := strip_facts hw
  have roof := (roof_box hw).2
  have dp : 0<f.C-a/2 := by dsimp [Data.C,a]; linarith only [ah,f.Llo,f.ehi]
  have length : 0≤1+f.e+(pole f s-a) := by dsimp [pole,Data.C,a]; linarith only [f.Llo,ah,sl]
  have pr := mul_le_mul_of_nonneg_left roof length
  have budget : (1+f.e+(pole f s-a))*f.roof (a/2)≤(4/3)*(f.C-a/2) := by
    dsimp only [pole,Data.C,a] at pr ⊢; linarith only [pr,ah,f.Llo,f.ehi,sh]
  change threshold f s a≤threshold f 0 a+(4/3)*s
  unfold threshold
  rw [div_add',div_le_div_iff_of_pos_right dp]
  · have grow := mul_le_mul_of_nonneg_right budget sl
    dsimp only [pole] at grow ⊢
    linarith only [grow]
  · exact dp.ne'

theorem tile_cover (f : Data) {s : ℝ} (sl : 0≤s) (sh : s≤1/16) :
    {p | f.tile f.scorePatch p} ⊆ {p | f.tile (patch f s) p} ∪ band (1/4) (1/2) (physicalFloor f) (2*s/3) := by
  intro p h
  rcases h with h|⟨w,i,j,hw,rfl⟩
  · exact Or.inl (Or.inl h)
  rcases hw.2 with h|h|⟨rfl,rfl,old⟩
  · exact Or.inl (Or.inr ⟨w,i,j,⟨hw.1,Or.inl h⟩,rfl⟩)
  · exact Or.inl (Or.inr ⟨w,i,j,⟨hw.1,Or.inr (Or.inl h)⟩,rfl⟩)
  by_cases stay : patch f s w
  · exact Or.inl (Or.inr ⟨w,0,0,⟨hw.1,Or.inr (Or.inr ⟨rfl,rfl,stay⟩)⟩,rfl⟩)
  right
  obtain ⟨_,_,az,za,_⟩ := strip_facts hw.1
  have den : 0<f.C-Data.a w/2 := by dsimp only [Data.C]; linarith only [za,f.Llo,f.ehi]
  have tlo : threshold f 0 (Data.a w)≤f.n w := by
    apply (div_le_iff₀ den).2
    simpa only [pole,add_zero] using le_of_lt old
  have thi : f.n w≤threshold f s (Data.a w) := (le_div_iff₀ den).2 (le_of_not_gt stay)
  have chi := thi.trans (threshold_change sl sh hw.1)
  have x : 1-2*(lift w 0 0).1=Data.a w := by dsimp [lift,Data.a,RefinedRowGeometry.a]; push_cast; ring
  have phys : 2*(lift w 0 0).2=1-f.L+Data.a w+f.n w := by
    dsimp [Data.a,RefinedRowGeometry.a,lift,Data.n]; push_cast; ring
  change ((1/4:ℝ)≤(lift w 0 0).1 ∧ (lift w 0 0).1≤1/2) ∧
    physicalFloor f (lift w 0 0).1≤(lift w 0 0).2 ∧ (lift w 0 0).2≤physicalFloor f (lift w 0 0).1+2*s/3
  unfold physicalFloor
  rw [x]
  exact ⟨⟨by linarith only [x,za],by linarith only [x,az]⟩,
    by linarith only [phys,tlo],by linarith only [phys,chi]⟩

theorem area_cost (f : Data) {s : ℝ} (sl : 0≤s) (sh : s≤1/16) :
    volume {p | f.tile f.scorePatch p} ≤ volume {p | f.tile (patch f s) p}+ENNReal.ofReal (s/6) := by
  have first : volume {p | f.tile f.scorePatch p} ≤
      volume ({p | f.tile (patch f s) p} ∪ band (1/4) (1/2) (physicalFloor f) (2*s/3)) :=
    measure_mono (tile_cover f sl sh)
  have h := first.trans (measure_union_le _ _)
  rw [volume_band _ _ _ _ (measurable_floor f) (by positivity : 0≤2*s/3)] at h
  convert h using 2 <;> congr 1 <;> ring

#print axioms area_cost
end
end RidgePoleTrade
