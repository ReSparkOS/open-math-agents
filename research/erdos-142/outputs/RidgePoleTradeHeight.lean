import RidgePoleTradeRank

namespace RidgePoleTrade
open HorizonRidgeParameters
open HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt ModRow lift)
open RefinedTileHeight (chord energy basePoint baseCoord)
open private base_coord_lift reverse_row from RefinedTileHeight
open private box_energy box_chord from ThreeSupportTile
noncomputable section

def offset (f : Data) := 2*ParametricSlantOld.M f.e+3
def factor (f : Data) := (offset f+5)/f.e^2
def cap (f : Data) (s : ℝ) (k : ℕ) := offset f+factor f*(1+128*(3*ceiling f s)^k)+1

theorem admissible (f : Data) {s : ℝ} (sl : 0≤s) (sh : s≤1/16) (m : ℕ)
    (enough : 1≤(m:ℝ)*(f.e+s)) :
    MeasurableSet {p | f.tile (patch f s) p} ∧ ∃ V : Pt → ℝ, Measurable V ∧
    (∀ p, f.tile (patch f s) p → 0≤V p ∧ V p≤cap f s (m*5)) ∧
    (∀ x y z, f.tile (patch f s) x → f.tile (patch f s) y → f.tile (patch f s) z →
      ModRow x y z → chord x z≤V x+V z-2*V y) := by
  classical
  let k := m*5
  let M := ParametricSlantOld.M f.e
  let A := offset f
  let D := factor f
  let G (w : Pt) := A+D*rank f s k w+energy w
  let V (p : Pt) := if f.P p then ParametricSlantOld.oldHeight f.e p else G (basePoint p)
  have mp : 0≤M := by dsimp [M,ParametricSlantOld.M]; positivity
  have apos : 0≤A := by change 0≤2*M+3; linarith only [mp]
  have dp : 0≤D := div_nonneg (by change 0≤A+5; linarith only [apos]) (sq_nonneg _)
  have paid : D*f.e^2=A+5 := div_mul_cancel₀ _ (pow_ne_zero _ f.epos.ne')
  have old {p : Pt} (hp : f.P p) : V p=ParametricSlantOld.oldHeight f.e p := if_pos hp
  have fresh {w : Pt} {i j : ℤ} (h : f.Q (patch f s) w i j) : V (lift w i j)=G w := by
    have tags := Q_tag_bounds h
    have a := base_coord_lift w.1 i ⟨h.1.1.1,h.1.1.2.1⟩ tags.1
    have b := base_coord_lift w.2 j h.1.1.2.2 tags.2
    change (if f.P _ then _ else _)=_
    rw [if_neg (fun hp => P_lift_disjoint hp h rfl)]
    exact congrArg G (Prod.ext a b)
  have gb {w : Pt} (h : f.strip w) : A≤G w ∧ G w≤cap f s k := by
    obtain ⟨lo,hi⟩ := rank_bounds sl sh k h
    obtain ⟨small,large⟩ := box_energy h.1
    change A≤A+D*rank f s k w+energy w ∧
      A+D*rank f s k w+energy w≤A+D*(1+128*(3*ceiling f s)^k)+1
    constructor <;> linarith only [small,large,mul_nonneg dp ((sq_nonneg _).trans lo),
      mul_le_mul_of_nonneg_left hi dp]
  have capM : M≤cap f s k := by
    have cp : 0≤ceiling f s := by dsimp [ceiling]; positivity
    have positive : 0≤1+128*(3*ceiling f s)^k := by positivity
    change M≤(2*M+3)+D*(1+128*(3*ceiling f s)^k)+1
    linarith only [mp,mul_nonneg dp positive]
  have bound (p : Pt) (h : f.tile (patch f s) p) : 0≤V p ∧ V p≤cap f s k := by
    rcases h with o|⟨w,i,j,h,rfl⟩
    · rw [old o]; exact ⟨(f.old_bounds p o).1,(f.old_bounds p o).2.trans capM⟩
    · rw [fresh h]; exact ⟨apos.trans (gb h.1).1,(gb h.1).2⟩
  have mixed {p x y : Pt} {i j u v : ℤ} (hp : f.P p) (hx : f.Q (patch f s) x i j)
      (hy : f.Q (patch f s) y u v) (r : ModRow p (lift y u v) (lift x i j)) : 3≤G x-2*G y := by
    have g := mul_le_mul_of_nonneg_left (rank_mixed sl sh m enough hp hx hy r) dp
    rw [paid] at g
    change A+5≤D*(rank f s k x-2*rank f s k y) at g
    dsimp [G]; linarith only [g,(box_energy hx.1.1).1,(box_energy hy.1.1).2]
  have allnew {x y z : Pt} {i j u v a b : ℤ} (hx : f.Q (patch f s) x i j)
      (hy : f.Q (patch f s) y u v) (hz : f.Q (patch f s) z a b)
      (r : ModRow (lift x i j) (lift y u v) (lift z a b)) :
      chord (lift x i j) (lift z a b)≤G x+G z-2*G y := by
    have mid := mul_le_mul_of_nonneg_left (rank_mid sl sh k hx hy hz r) dp
    obtain ⟨fx,fy,rfl,rfl⟩ := all_new_midpoint hx hy hz r
    have iden : energy x+energy z-2*energy y=chord (lift x i j) (lift z i j) := by
      dsimp only [energy,chord,lift]
      rw [show y.1=(x.1+z.1)/2 by linarith only [fx],show y.2=(x.2+z.2)/2 by linarith only [fy]]
      ring
    dsimp only [G]; linarith only [iden,mid]
  have mb : Measurable baseCoord := by
    unfold baseCoord; apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
  have mg : Measurable G := by
    dsimp only [G,rank,perspective,CriticalCutRank.rank,Data.n,Data.a,RefinedRowGeometry.a,energy]
    fun_prop
  have mv : Measurable V := Measurable.ite f.measurable_P
    (ParametricSlantOld.measurable_oldHeight _) (mg.comp ((mb.comp measurable_fst).prodMk (mb.comp measurable_snd)))
  refine ⟨tile_measurable (measurable_patch f s),V,mv,bound,?_⟩
  intro x y z hx hy hz r
  have diam := box_chord (tile_unit _ hx) (tile_unit _ hz)
  rcases hy with yo|⟨w,u,v,hw,rfl⟩
  · rw [old yo]
    have yp := (f.old_bounds y yo).2
    change _≤M at yp
    rcases hx with xo|⟨x,i,j,hx,rfl⟩
    · rw [old xo]; rcases hz with zo|⟨z,i,j,hz,rfl⟩
      · rw [old zo]; exact f.old_gain xo yo zo r
      · rw [fresh hz]; have g := (gb hz.1).1
        change 2*M+3≤_ at g
        linarith only [diam,g,(f.old_bounds x xo).1,yp]
    · rw [fresh hx]; have g := (gb hx.1).1
      change 2*M+3≤_ at g
      linarith only [diam,g,(bound z hz).1,yp]
  · rw [fresh hw]
    rcases hx with xo|⟨x,i,j,hx,rfl⟩
    · rw [old xo]; rcases hz with zo|⟨z,i,j,hz,rfl⟩
      · exact False.elim (old_old_no_new xo zo hw r)
      · rw [fresh hz]; linarith only [diam,mixed xo hz hw r,(f.old_bounds x xo).1]
    · rw [fresh hx]; rcases hz with zo|⟨z,a,b,hz,rfl⟩
      · rw [old zo]; linarith only [diam,mixed zo hx hw (reverse_row r),(f.old_bounds z zo).1]
      · rw [fresh hz]; exact allnew hx hw hz r

#print axioms admissible
end
end RidgePoleTrade
