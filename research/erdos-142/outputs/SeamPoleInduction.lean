import SeamPoleScore

namespace SeamPoleFamily
open RefinedRowGeometry (Pt)
noncomputable section

structure Score (ts : List Pole) where
  v : Pt → ℝ
  floor : ℝ
  pos : 0<floor
  measurable : Measurable v
  bounds : ∀ {w}, Base w → floor≤v w ∧ v w≤1
  midpoint : ∀ {u m z : Pt}, Base u → Base z → u.1+z.1=2*m.1 → u.2+z.2=2*m.2 →
    2*v m≤v u+v z
  gain : ∀ {m z}, Base m → Base z → Step (gate ts) m z → 2*v m≤v z

private def initial : Score [] where
  v := Prod.snd
  floor := 1/100000000
  pos := by norm_num
  measurable := measurable_snd
  bounds := fun h => ⟨(HorizonGateFrame.base_box h).2.1.le,(HorizonGateFrame.base_unit h).2.2.2.le⟩
  midpoint := fun _ _ _ yy => yy.ge
  gain := by
    intro m z hm _ step
    rcases step with v|⟨_,up,g|⟨t,ht,_⟩⟩
    · exact v
    · linarith only [g,up,(HorizonGateFrame.base_unit hm).2.2.1]
    · simp at ht

theorem nested {p q : Pole} {z : Pt} (vp : Valid p) (vq : Valid q)
    (order : p.1≤q.1) (hz : Base z) (hl : 0≤2*b-1-z.1)
    (g : curved p z) : curved q z := by
  have x := (HorizonGateFrame.base_box hz).1.1
  have xu := (HorizonGateFrame.base_unit hz).2.1.le
  have P := (real_valid vp).2.1
  have Q := (real_valid vq).2.1
  have cq : (p.1:ℝ)≤q.1 := by exact_mod_cast order
  have dp : 0<(1+z.1)/2-p.1 := by linarith only [x,P]
  have dq : 0<(1+z.1)/2-q.1 := by linarith only [x,Q]
  have gr := BufferedPoleUnion.guard_nested cq xu dq
  have positive := mul_nonneg (by norm_num [rho] : 0≤rho) hl
  have old : rho*(2*b-1-z.1)*((z.1-p.1)/((1+z.1)/2-p.1))≤z.2 := by
    rw [←mul_div_assoc,div_le_iff₀ dp]
    exact g
  unfold curved den
  apply (div_le_iff₀ dq).mp
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left gr positive).trans old

def extend {ts : List Pole} (score : Score ts) (q : Pole) (vq : Valid q)
    (prior : ∀ p∈ts, Valid p ∧ p.1≤q.1) : Score (q::ts) where
  v := fun w => max (scale*score.v w) (bump q w)
  floor := scale*score.floor
  pos := mul_pos scale_pos score.pos
  measurable := (measurable_const.mul score.measurable).max (measurable_bump q)
  bounds := by
    intro w hw
    obtain ⟨lo,hi⟩ := score.bounds hw
    exact ⟨(mul_le_mul_of_nonneg_left lo scale_pos.le).trans (le_max_left _ _),
      max_le ((mul_le_mul_of_nonneg_left hi scale_pos.le).trans (by simpa using scale_le)) (bump_le vq hw)⟩
  midpoint := by
    intro u m z hu hz xx yy
    rcases le_total (scale*score.v m) (bump q m) with h|h
    · rw [max_eq_right h]
      exact (bump_mid vq hu hz xx yy).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    · rw [max_eq_left h]
      have g := mul_le_mul_of_nonneg_left (score.midpoint hu hz xx yy) scale_pos.le
      rw [mul_add,mul_left_comm] at g
      exact g.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  gain := by
    intro m z hm hz st
    have dich : Step (gate ts) m z ∨ admits q z := by
      rcases st with v|⟨far,up,g|⟨p,hp,g⟩⟩
      · exact Or.inl (Or.inl v)
      · exact Or.inl (Or.inr ⟨far,up,Or.inl g⟩)
      · rcases List.mem_cons.mp hp with rfl|hp
        · exact Or.inr g
        · exact Or.inl (Or.inr ⟨far,up,Or.inr ⟨p,hp,g⟩⟩)
    have bst : Step (curved q) m z := by
      rcases st with v|⟨far,up,gatez⟩
      · exact Or.inl v
      · right
        refine ⟨far,up,?_⟩
        rcases gatez with g|⟨p,hp,g⟩
        · exfalso; linarith only [g,up,(HorizonGateFrame.base_unit hm).2.2.1]
        · rcases List.mem_cons.mp hp with rfl|hp
          · exact g.1
          · obtain ⟨vp,le⟩ := prior p hp
            exact nested vp vq le hz ((HorizonGateFrame.base_unit hm).2.2.1.le.trans up) g.1
    exact BufferedPoleUnion.combine scale_pos.le (score.bounds hm).2 (bump_step vq hm hz bst)
      (dich.imp (score.gain hm hz) (pays vq hz))

def build (ts : List Pole) (valid : ∀ p∈ts, Valid p)
    (order : ts.Pairwise fun p q => q.1≤p.1) : Score ts := by
  induction ts with
  | nil => exact initial
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    have val : ∀ q∈ps, Valid q := fun q h => valid q (List.mem_cons_of_mem _ h)
    exact extend (ih val tail) p (valid p (List.mem_cons_self ..)) (fun q h => ⟨val q h,head q h⟩)

#print axioms extend
#print axioms build
end
end SeamPoleFamily
