import ProgressionMassWitness
import TileHaarMass
import Mathlib.MeasureTheory.Group.Prod

/-! Actual interval areas and Haar progression masses for dilated integer caps. -/
namespace ArcMidpointMass
open MeasureTheory Set IntegerHeightSlice
open scoped ENNReal
noncomputable section

def lower (N a : ℕ) : ℝ := (2*(a:ℝ))/(4*N)
def upper (N a : ℕ) : ℝ := (2*(a:ℝ)+1)/(4*N)
def cell (N a : ℕ) := Ico (lower N a) (upper N a)
def tiles (N : ℕ) (A : Finset ℕ) : Set ℝ := ⋃ a ∈ A, cell N a

private theorem scaled {N a : ℕ} (hN : 0<N) {x : ℝ} :
    x∈cell N a ↔ 2*(a:ℝ)≤x*(4*N) ∧ x*(4*N)<2*a+1 := by
  have den : (0:ℝ)<4*N := by positivity
  exact and_congr (div_le_iff₀ den) (lt_div_iff₀ den)

private theorem half {N : ℕ} {A : Finset ℕ} (hN : 0<N) (sub : A ⊆ Finset.range N)
    {x : ℝ} (h : x∈tiles N A) : 0≤x ∧ x<1/2 := by
  simp only [tiles,mem_iUnion] at h
  obtain ⟨a,ha,hx⟩ := h
  have al : (a:ℝ)+1≤N := by exact_mod_cast Finset.mem_range.mp (sub ha)
  have den : (0:ℝ)<4*N := by positivity
  exact ⟨(by unfold lower; positivity : 0≤lower N a).trans hx.1,
    hx.2.trans_le ((div_le_iff₀ den).2 (by linarith))⟩

private theorem same {N a b c : ℕ} {A : Finset ℕ} (hN : 0<N)
    (free : ThreeAPFree (A:Set ℕ)) (ha : a∈A) (hb : b∈A) (hc : c∈A)
    {x y z : ℝ} (hx : x∈cell N a) (hy : y∈cell N b) (hz : z∈cell N c)
    (mid : x+z=2*y) : a=b ∧ c=b := by
  obtain ⟨xlo,xhi⟩ := (scaled hN).1 hx
  obtain ⟨ylo,yhi⟩ := (scaled hN).1 hy
  obtain ⟨zlo,zhi⟩ := (scaled hN).1 hz
  have eqn := congrArg (fun v : ℝ => v*(4*N)) mid
  have left : (a:ℝ)+c < (b+b:ℝ)+1 := by linarith
  have right : (b+b:ℝ) < (a:ℝ)+c+1 := by linarith
  have l : a+c<b+b+1 := by exact_mod_cast left
  have r : b+b<a+c+1 := by exact_mod_cast right
  have ab := free ha hb hc (by omega : a+c=b+b)
  exact ⟨ab,by omega⟩

def wedge (l r : ℝ) : Set (ℝ×ℝ) :=
  {p | p.1∈Ico l r ∧ p.2∈Ico ((p.1+l)/2) ((p.1+r)/2)}

private theorem wedge_meas (l r : ℝ) : MeasurableSet (wedge l r) := by
  exact (measurable_fst measurableSet_Ico).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
    (measurableSet_lt measurable_snd (by fun_prop)))

private theorem wedge_volume (l r : ℝ) :
    volume (wedge l r) = ENNReal.ofReal ((r-l)/2)*ENNReal.ofReal (r-l) := by
  classical
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (wedge_meas l r)]
  have sectionMass (x : ℝ) : volume (Prod.mk x ⁻¹' wedge l r) =
      (Ico l r).indicator (fun _ => ENNReal.ofReal ((r-l)/2)) x := by
    by_cases hx : x∈Ico l r
    · rw [indicator_of_mem hx]
      have eqn : Prod.mk x ⁻¹' wedge l r = Ico ((x+l)/2) ((x+r)/2) := by
        ext y
        exact and_iff_right hx
      rw [eqn,Real.volume_Ico,show (x+r)/2-(x+l)/2=(r-l)/2 by ring]
    · rw [indicator_of_notMem hx]
      have eqn : Prod.mk x ⁻¹' wedge l r = ∅ := by
        ext y
        exact ⟨fun h => (hx h.1).elim,False.elim⟩
      simp [eqn]
  simp_rw [sectionMass]
  rw [lintegral_indicator_const measurableSet_Ico,Real.volume_Ico]

def ordinary (T : Set ℝ) : Set (ℝ×ℝ) :=
  {p | p.1∈T ∧ p.2∈T ∧ 2*p.2-p.1∈T}

private theorem ordinary_eq {A : Finset ℕ} {N : ℕ} (hn : 0<N)
    (free : ThreeAPFree (A:Set ℕ)) :
    ordinary (tiles N A) = ⋃ a∈A, wedge (lower N a) (upper N a) := by
  ext ⟨x,y⟩
  simp only [ordinary,tiles,mem_ofPred_eq,mem_iUnion,wedge,cell]
  constructor
  · rintro ⟨⟨a,ha,hx⟩,⟨b,hb,hy⟩,c,hc,hz⟩
    obtain ⟨rfl,rfl⟩ := same hn free ha hb hc hx hy hz (by ring)
    exact ⟨_,ha,hx,by linarith [hz.1],by linarith [hz.2]⟩
  · rintro ⟨a,ha,hx,lo,hi⟩
    exact ⟨⟨a,ha,hx⟩,⟨a,ha,by linarith [hx.1],by linarith [hx.2]⟩,
      a,ha,by linarith,by linarith⟩

private theorem disjoint_cells {N a b : ℕ} (hn : 0<N) (hab : a≠b) :
    Disjoint (cell N a) (cell N b) := by
  apply Set.disjoint_left.2
  intro x hx hy
  obtain ⟨xl,xu⟩ := (scaled hn).1 hx
  obtain ⟨yl,yu⟩ := (scaled hn).1 hy
  rcases lt_or_gt_of_ne hab with h | h
  · have gap : (a:ℝ)+1≤b := by exact_mod_cast h
    linarith
  · have gap : (b:ℝ)+1≤a := by exact_mod_cast h
    linarith

private theorem cell_width {N : ℕ} (_hn : 0<N) (a : ℕ) :
    upper N a-lower N a=1/(4*(N:ℝ)) := by
  unfold upper lower
  ring

theorem ordinary_volume {A : Finset ℕ} {N : ℕ} (hn : 0<N)
    (free : ThreeAPFree (A:Set ℕ)) :
    volume.real (ordinary (tiles N A)) = (A.card:ℝ)/(32*(N:ℝ)^2) := by
  rw [ordinary_eq hn free, measureReal_biUnion_finset ?_ ?_ (fun a _ => by
    rw [wedge_volume]; finiteness)]
  · have pos : 0<(4:ℝ)*N := by positivity
    simp only [measureReal_def,wedge_volume,cell_width hn,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0≤1/(4*(N:ℝ))/2),
      ENNReal.toReal_ofReal (by positivity : 0≤1/(4*(N:ℝ))),
      Finset.sum_const, nsmul_eq_mul]
    ring
  · intro a ha b hb ne
    apply Set.disjoint_left.2
    intro p hp hq
    exact Set.disjoint_left.mp (disjoint_cells hn ne) hp.1 hq.1
  · exact fun _ _ => wedge_meas _ _

#print axioms ordinary_volume

private theorem tiles_meas (N : ℕ) (A : Finset ℕ) : MeasurableSet (tiles N A) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ico

private theorem ordinary_meas {T : Set ℝ} (hm : MeasurableSet T) : MeasurableSet (ordinary T) :=
  (measurable_fst hm).inter ((measurable_snd hm).inter
    ((show Measurable (fun p : ℝ×ℝ => 2*p.2-p.1) by fun_prop) hm))

private theorem coe_rep (t : UnitAddCircle) : ((representative t : ℝ):UnitAddCircle)=t :=
  (AddCircle.equivIco 1 0).symm_apply_apply t

private theorem rep_coe {x : ℝ} (h : x∈Ico (0:ℝ) 1) :
    representative (x:UnitAddCircle)=x := by
  have hh : x∈Ico (0:ℝ) (0+1) := by simpa using h
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hh)

def arcs (N : ℕ) (A : Finset ℕ) : Set UnitAddCircle := representative ⁻¹' tiles N A

/-- The standard midpoint-and-step parameterization on two independent Haar variables. -/
def rows (S : Set UnitAddCircle) : Set (UnitAddCircle×UnitAddCircle) :=
  {p | p.1-p.2∈S ∧ p.1∈S ∧ p.1+p.2∈S}

/-- Same Haar mass in the slope-offset coordinates of a sampled integer orbit. -/
theorem slope_offset_mass {S : Set UnitAddCircle} (hm : MeasurableSet S) :
    volume.real {p : UnitAddCircle×UnitAddCircle |
      p.2∈S ∧ p.1+p.2∈S ∧ 2 • p.1+p.2∈S} = volume.real (rows S) := by
  let sh := fun p : UnitAddCircle×UnitAddCircle => (p.1+p.2,p.1)
  have preserves : MeasurePreserving sh :=
    Measure.measurePreserving_swap.comp (measurePreserving_prod_add volume volume)
  have meas : MeasurableSet (rows S) :=
    ((measurable_fst.sub measurable_snd) hm).inter
      ((measurable_fst hm).inter ((measurable_fst.add measurable_snd) hm))
  have eqn : {p : UnitAddCircle×UnitAddCircle |
      p.2∈S ∧ p.1+p.2∈S ∧ 2 • p.1+p.2∈S} = sh ⁻¹' rows S := by
    ext ⟨s,o⟩
    change (o∈S ∧ s+o∈S ∧ 2 • s+o∈S) ↔ (s+o-s∈S ∧ s+o∈S ∧ s+o+s∈S)
    rw [show s+o-s=o by abel,show s+o+s=2 • s+o by abel]
  rw [eqn,measureReal_def,measureReal_def,preserves.measure_preimage meas.nullMeasurableSet]

private theorem mod_free {N : ℕ} {A : Finset ℕ} (hn : 0<N) (sub : A ⊆ Finset.range N)
    (u v : UnitAddCircle) (x : representative u∈tiles N A) (y : representative v∈tiles N A) :
    representative (v+v-u)∈tiles N A ↔ 2*representative v-representative u∈tiles N A := by
  have hx := half hn sub x
  have hy := half hn sub y
  constructor
  · intro z
    have hz := half hn sub z
    have row : representative u+representative (v+v-u)=representative v+representative v := by
      apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=(0:ℝ)) (p:=(1:ℝ))
        (by change 0≤_ ∧ _<_; constructor <;> linarith [hx.1,hx.2,hz.1,hz.2])
        (by change 0≤_ ∧ _<_; constructor <;> linarith [hy.1,hy.2])).mp
      simp only [AddCircle.coe_add,coe_rep]
      abel
    rwa [show 2*representative v-representative u = representative (v+v-u) by linarith]
  · intro z
    have hz := half hn sub z
    have same : ((2*representative v-representative u:ℝ):UnitAddCircle) = v+v-u := by
      rw [two_mul,AddCircle.coe_sub,AddCircle.coe_add,coe_rep,coe_rep]
    rw [←same,rep_coe ⟨hz.1,by linarith [hz.2]⟩]
    exact z

theorem haar_mass {A : Finset ℕ} {N : ℕ} (hn : 0<N) (sub : A ⊆ Finset.range N)
    (free : ThreeAPFree (A:Set ℕ)) :
    volume.real (rows (arcs N A)) = (A.card:ℝ)/(32*(N:ℝ)^2) := by
  let T := tiles N A
  let coordinates := Prod.map representative representative
  let U := coordinates ⁻¹' ordinary T
  let shear := fun p : UnitAddCircle×UnitAddCircle => (p.1+p.2,p.1)
  have event : rows (arcs N A) = shear ⁻¹' U := by
    ext ⟨y,t⟩
    change (representative (y-t)∈T ∧ representative y∈T ∧ representative (y+t)∈T) ↔
      (representative (y+t)∈T ∧ representative y∈T ∧
        2*representative y-representative (y+t)∈T)
    have add : y+y-(y+t)=y-t := by abel
    constructor
    · rintro ⟨hz,hy,hx⟩
      exact ⟨hx,hy,(mod_free hn sub _ _ hx hy).1 (add ▸ hz)⟩
    · rintro ⟨hx,hy,hz⟩
      exact ⟨add ▸ (mod_free hn sub _ _ hx hy).2 hz,hy,hx⟩
  have preserves : MeasurePreserving shear := by
    exact Measure.measurePreserving_swap.comp (measurePreserving_prod_add volume volume)
  have hm := ordinary_meas (tiles_meas N A)
  have hp := TileHaarMass.representative_preserving.prod TileHaarMass.representative_preserving
  have um : MeasurableSet U := hp.measurable hm
  have restricts := hp.measure_preimage hm.nullMeasurableSet
  have box : ordinary T ⊆ Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1 := by
    intro p h
    have x := half hn sub h.1
    have y := half hn sub h.2.1
    exact ⟨⟨x.1,by linarith [x.2]⟩,⟨y.1,by linarith [y.2]⟩⟩
  rw [Measure.prod_restrict,Measure.restrict_apply hm,inter_eq_self_of_subset_left box] at restricts
  rw [event,measureReal_def,preserves.measure_preimage um.nullMeasurableSet]
  change ((volume.prod volume) (Prod.map representative representative ⁻¹' ordinary (tiles N A))).toReal = _
  rw [restricts]
  exact ordinary_volume hn free

theorem haar_density {A : Finset ℕ} {N : ℕ} (hn : 0<N) (sub : A ⊆ Finset.range N) :
    volume.real (arcs N A) = (A.card:ℝ)/(4*(N:ℝ)) := by
  have hm := tiles_meas N A
  have box : tiles N A ⊆ Ico (0:ℝ) 1 := fun _ h => ⟨(half hn sub h).1,by linarith [(half hn sub h).2]⟩
  have m := TileHaarMass.representative_preserving.measure_preimage hm.nullMeasurableSet
  rw [Measure.restrict_apply hm,inter_eq_self_of_subset_left box] at m
  rw [arcs,measureReal_def,m]
  change volume.real (⋃ a∈A,cell N a) = _
  rw [measureReal_biUnion_finset (fun _ _ _ _ ne => disjoint_cells hn ne)
    (fun _ _ => measurableSet_Ico) (fun _ _ => by rw [cell,Real.volume_Ico]; finiteness)]
  simp only [measureReal_def,cell,Real.volume_Ico,cell_width hn,ENNReal.toReal_ofReal
    (by positivity : 0≤1/(4*(N:ℝ))),Finset.sum_const,nsmul_eq_mul]
  ring

theorem roth_haar_witness (N : ℕ) (hn : 0<N) :
    ∃ S : Set UnitAddCircle, MeasurableSet S ∧
      volume.real S = (rothNumberNat N:ℝ)/(4*N) ∧
      volume.real (rows S) = (rothNumberNat N:ℝ)/(32*(N:ℝ)^2) ∧
      ∀ P : ℝ, P≤(N:ℝ)^2/4 →
        (31/128:ℝ)*rothNumberNat N ≤ N*volume.real S - P*volume.real (rows S) := by
  obtain ⟨A,sub,card,free⟩ := rothNumberNat_spec N
  have dens := haar_density hn sub
  have mass := haar_mass hn sub free
  rw [card] at dens mass
  refine ⟨arcs N A,TileHaarMass.representative_preserving.measurable (tiles_meas N A),
    dens,mass,?_⟩
  intro P budget
  rw [dens,mass]
  exact ProgressionMassWitness.scalar_bound hn _ budget

#print axioms haar_mass
#print axioms slope_offset_mass
#print axioms roth_haar_witness
end
end ArcMidpointMass
