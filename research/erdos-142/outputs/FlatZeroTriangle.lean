import FlatZeroReturnPaths
import DyadicHeightBarrier

/-! Concrete bracketing and a convex, open chart of actual odd bases for
the flat-wall zero-sheet obstruction. All points below are deficit pairs. -/
namespace FlatZeroTriangle
open FlatCornerGeometry FlatCornerTile FlatZeroReturnPaths Set Filter Topology
noncomputable section
set_option maxHeartbeats 4000000

def far (x t : ℝ) : Pt := child t (child t (top x t))
def det (u w q : Pt) : ℝ :=
  (w.1-u.1)*(u.2-q.2)+(q.1-u.1)*(w.2-u.2)

def chart (u : Pt) : Set Pt := {r |
  0<r.1 ∧ r.1<1/2 ∧ ε<r.2 ∧ r.2<3/8 ∧ r.1+r.2<7/12 ∧
  (if u.2<1/4 then r.2<1/4 else r.2<1/4+r.1-(1/12+ξ-δ))}

theorem isOpen_chart (u : Pt) : IsOpen (chart u) := by
  unfold chart
  split_ifs <;> simp only [Set.ofPred_and]
  all_goals repeat' first | apply IsOpen.inter | (apply isOpen_lt <;> fun_prop)

private theorem combine_lt {a b x y c : ℝ} (ha : 0≤a) (hb : 0≤b)
    (sum : a+b=1) (hx : x<c) (hy : y<c) : a*x+b*y<c := by
  by_cases ap : a=0
  · rw [ap] at sum ⊢; simp_all
  · have u := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ap))
    have v := mul_le_mul_of_nonneg_left hy.le hb
    linarith only [u,v,show a*c+b*c=c by rw [←add_mul,sum,one_mul]]

theorem convex_chart (u : Pt) : Convex ℝ (chart u) := by
  intro p hp q hq a b ha hb hs
  rcases hp with ⟨px,pX,py,pY,ps,pf⟩
  rcases hq with ⟨qx,qX,qy,qY,qs,qf⟩
  change (0<a*p.1+b*q.1 ∧ a*p.1+b*q.1<1/2 ∧ ε<a*p.2+b*q.2 ∧
    a*p.2+b*q.2<3/8 ∧ a*p.1+b*q.1+(a*p.2+b*q.2)<7/12 ∧ _)
  have X := combine_lt ha hb hs (neg_lt_zero.mpr px) (neg_lt_zero.mpr qx)
  have Y := combine_lt ha hb hs (neg_lt_neg py) (neg_lt_neg qy)
  have S := combine_lt ha hb hs ps qs
  refine ⟨by linarith only [X],combine_lt ha hb hs pX qX,?_,
    combine_lt ha hb hs pY qY,by linarith only [S],?_⟩
  · linarith only [Y]
  · change (if u.2<1/4 then a*p.2+b*q.2<1/4
        else a*p.2+b*q.2<1/4+(a*p.1+b*q.1)-(1/12+ξ-δ))
    split_ifs at pf qf ⊢
    · exact combine_lt ha hb hs pf qf
    · let z : ℝ := 1/4-(1/12+ξ-δ)
      have h := combine_lt ha hb hs (show p.2-p.1<z by dsimp [z]; linarith only [pf])
        (show q.2-q.1<z by dsimp [z]; linarith only [qf])
      dsimp [z] at h; linarith only [h]

theorem chart_inside (u : Pt) : ∀ p∈chart u, strip (base p) := by
  rintro p ⟨px,pX,py,pY,ps,pf⟩
  apply (strip_base _).2
  refine ⟨px,pX,py,pY,ps,?_⟩
  split_ifs at pf
  · exact Or.inl pf
  · right; linarith only [pf]

private theorem in_chart {u r : Pt} (hu : strip (base u)) (hr : strip (base r))
    (hx : u.1≤r.1) (hy : r.2≤u.2) : r∈chart u := by
  obtain ⟨_,_,_,_,_,uch⟩ := (strip_base _).1 hu
  obtain ⟨px,pX,py,pY,ps,_⟩ := (strip_base _).1 hr
  refine ⟨px,pX,py,pY,ps,?_⟩
  split_ifs with h
  · exact hy.trans_lt h
  · rcases uch with lo|hi
    · exact (h lo).elim
    · linarith

private theorem barycentric {x y : ℝ} {u w b : Pt}
    (hu : u.1<x) (hw : x<w.1) (hb : b.1=x) (hB : b.2<y)
    (hd : 0<det u w (x,y)) :
    ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=1 ∧
       (x,y)=α • u+β • w+γ • b := by
  let d := w.1-u.1
  have dp : 0<d := by dsimp [d]; linarith
  let j := (x-u.1)/d
  have jp : 0<j := div_pos (sub_pos.mpr hu) dp
  have jl : j<1 := by apply (div_lt_one dp).mpr; dsimp [d]; linarith
  have jd : j*d=x-u.1 := div_mul_cancel₀ _ dp.ne'
  let v := (1-j)*u.2+j*w.2
  have topid : d*(v-y)=det u w (x,y) := by
    change d*((1-j)*u.2+j*w.2-y) = d*(u.2-y)+(x-u.1)*(w.2-u.2)
    rw [←jd]; ring
  have vp : y<v := by
    have z : 0<d*(v-y) := topid ▸ hd
    exact sub_pos.mp ((mul_pos_iff_of_pos_left dp).mp z)
  let f := (y-b.2)/(v-b.2)
  have fp : 0<f := div_pos (sub_pos.mpr hB) (sub_pos.mpr (hB.trans vp))
  have fl : f<1 := by apply (div_lt_one (sub_pos.mpr (hB.trans vp))).mpr; linarith
  have fd : f*(v-b.2)=y-b.2 := div_mul_cancel₀ _ (sub_pos.mpr (hB.trans vp)).ne'
  refine ⟨f*(1-j),f*j,1-f,mul_pos fp (sub_pos.mpr jl),mul_pos fp jp,sub_pos.mpr fl,by ring,?_⟩
  apply Prod.ext
  · change x=f*(1-j)*u.1+f*j*w.1+(1-f)*b.1
    rw [hb]
    have ji : (1-j)*u.1+j*w.1=x := by dsimp [d] at jd; linarith only [jd]
    calc
      _ = f*x+(1-f)*x := by ring
      _ = _ := by nth_rw 1 [←ji]; ring
  · change y=f*(1-j)*u.2+f*j*w.2+(1-f)*b.2
    dsimp [v] at fd
    linarith only [fd]

private def admissibleTime (x y t : ℝ) : Prop :=
  t<x/100 ∧ t<(y-ε)/10 ∧ t<ε/10 ∧
  (top x t).1<x ∧ x<(far x t).1 ∧ (bottom x t).2<y ∧
  0<det (top x t) (far x t) (x,y) ∧
  (far x t).2<(top x t).2 ∧ (bottom x t).2<(top x t).2

private theorem exists_time {x y : ℝ} (hq : strip (base (x,y))) (ha : 7*x<6*pole)
    (height : y*(pole-x/2)<roof (x/2)*(pole-x)) :
    ∃ t : ℝ, 0<t ∧ admissibleTime x y t := by
  obtain ⟨hx,hX,hy,_,_,_⟩ := (strip_base _).1 hq
  change 0<x at hx
  change x<1/2 at hX
  change ε<y at hy
  have cap : (1/4:ℝ)≤roof (x/2) := by
    unfold roof shoulder
    exact le_min (by linarith) (le_min (by norm_num) (le_max_left _ _))
  have det0 : det (top x 0) (far x 0) (x,y) =
      3/4*(roof (x/2)*(pole-x)-y*(pole-x/2)) := by
    dsimp [det,far,child,top]
    ring
  have ds : 0<det (top x 0) (far x 0) (x,y) := by rw [det0]; linarith only [height]
  have at0 : admissibleTime x y 0 := by
    refine ⟨by linarith,by linarith,by norm_num [ε],?_,?_,?_,ds,?_,?_⟩
    · dsimp [top]; linarith
    · dsimp [far,child,top]; linarith only [ha]
    · dsimp [bottom]; linarith
    · dsimp [far,child,top]; linarith only [cap]
    · dsimp [bottom,top,ε]; linarith only [cap]
  have op : IsOpen {t : ℝ | admissibleTime x y t} := by
    simp only [admissibleTime,Set.ofPred_and]
    repeat' first | apply IsOpen.inter
    all_goals apply isOpen_lt <;> (try dsimp [det,far,child,top,bottom]) <;> fun_prop
  obtain ⟨r,rp,ball⟩ := Metric.isOpen_iff.mp op 0 at0
  exact ⟨r/2,by linarith,ball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (show 0<r/2 by linarith)]; linarith)⟩

theorem bracket {x y : ℝ} (hq : strip (base (x,y))) (ha : 7*x<6*pole)
    (height : y*(pole-x/2)<roof (x/2)*(pole-x)) :
    ∃ t : ℝ, 0<t ∧ t<x/100 ∧ t<(y-ε)/10 ∧ t<ε/10 ∧
      top x t∈chart (top x t) ∧ far x t∈chart (top x t) ∧ bottom x t∈chart (top x t) ∧
      ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=1 ∧
        (x,y)=α • top x t+β • far x t+γ • bottom x t := by
  obtain ⟨t,tp,ta,tn,te,xu,xw,by',d,wu,bu⟩ := exists_time hq ha height
  obtain ⟨h₁,_,h₃,_,h₅⟩ := five_strict_returns hq tp ta tn te
  have u := h₁.2.1
  have w := h₃.2.1
  have b := h₅.2.1
  exact ⟨t,tp,ta,tn,te,in_chart u u le_rfl le_rfl,in_chart u w (xu.trans xw).le wu.le,
    in_chart u b xu.le bu.le,barycentric xu xw rfl by' d⟩

#print axioms isOpen_chart
#print axioms convex_chart
#print axioms chart_inside
#print axioms bracket
end
end FlatZeroTriangle
