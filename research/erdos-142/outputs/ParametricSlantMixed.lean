import ParametricSlantOld
import ParametricSlantUpper

/-! Upper mixed-return geometry for an arbitrary admissible paired wall. -/
namespace ParametricSlantMixed
open ParametricSlantOld (Frame P)
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open private carry01 from RefinedRowGeometry

noncomputable section

def level (L : ℝ) (w : Pt) : ℝ := w.1+w.2-2+L
def a (w : Pt) : ℝ := 1-w.1
def b (w : Pt) : ℝ := 1-w.2

theorem upper_geometry {F : Frame} {L ε : ℝ} {p e m : Pt} {i j u v : ℤ}
    (relation : 2*F.c=3-L) (Blo : 1≤F.B) (Lpos : 0≤L)
    (ep : 0≤ε) (hp : P F ε p) (upper : F.B < p.1+p.2)
    (eu : unitOpen e) (mu : unitOpen m) (ea : a e<1/2) (ma : a m<1/2)
    (en : 0≤level L e)
    (mn : 0≤level L m) (mN : level L m≤1/2)
    (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) :
    level L e-2*level L m=2*(F.c-(p.1+p.2)) ∧
      2*F.tau (p.1+p.2) ≤ 2*b m-b e := by
  obtain ⟨⟨e1,e2,e3,e4⟩,⟨m1,m2,m3,m4⟩⟩ := And.intro eu mu
  have trim := mul_nonneg F.modulusPos.le ep
  have wall := F.wallCap _ upper hp.2.1
  obtain ⟨⟨px,pX,py,pY⟩,cap,ps⟩ := hp
  obtain ⟨k,l,rx,ry⟩ := row
  unfold lift at rx ry
  let k' := k+u
  let l' := l+v
  have fx : p.1+(e.1+i)/2=m.1+(k':ℤ) := by dsimp [k']; push_cast; linarith only [rx]
  have fy : p.2+(e.2+j)/2=m.2+(l':ℤ) := by dsimp [l']; push_cast; linarith only [ry]
  have it : 0≤(i:ℝ) ∧ (i:ℝ)≤1 := by rcases odd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have jt : 0≤(j:ℝ) ∧ (j:ℝ)≤1 := by rcases odd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have ks := carry01 ⟨px,pX⟩ (show 0<(e.1+i)/2 ∧ (e.1+i)/2<1 by constructor <;> linarith) ⟨m1,m2⟩ fx
  have ls := carry01 ⟨py,pY⟩ (show 0<(e.2+j)/2 ∧ (e.2+j)/2<1 by constructor <;> linarith) ⟨m3,m4⟩ fy
  unfold level at en mn mN ⊢
  unfold b
  unfold a at ea ma
  clear rx ry
  rcases odd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases ks with h|h <;> rcases ls with g|g <;>
    rw [h] at fx <;> rw [g] at fy <;> norm_num at fx fy
  all_goals rcases ps with ⟨_,_,w⟩ | ⟨_,w,_⟩ | ⟨s₁,_,_,s₂⟩
  all_goals first | (exfalso; linarith) | exact ⟨by linarith,by linarith⟩

theorem upper_root {F : Frame} {L ξ ε : ℝ} {p e m : Pt} {i j u v : ℤ}
    (relation : 2*F.c=3-L) (Blo : 1≤F.B) (Lpos : 0≤L) (ξn : 0≤ξ)
    (ep : 0≤ε) (hp : P F ε p) (upper : F.B < p.1+p.2)
    (eu : unitOpen e) (mu : unitOpen m) (ea : a e<1/2) (ma : a m<1/2)
    (en : 0≤level L e) (mn : 0≤level L m) (mN : level L m≤1/2)
    (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j))
    {U : ℝ → ℝ} (half : ∀ r, 0≤r → 1/2≤U r)
    (major : ∀ r, 0≤r → (L-1/2-ξ)+r≤(2*(L-1/2-ξ)+r)*U r)
    (wall : ξ*U (2*(F.c-(p.1+p.2))) ≤ F.tau (p.1+p.2)) :
    level L m*(L-ξ-a e)≤level L e*(L-ξ-a m) := by
  obtain ⟨levelEq,clear⟩ := upper_geometry relation Blo Lpos ep hp upper eu mu ea ma en mn mN odd row
  have rp : 0≤level L e-2*level L m := by rw [levelEq]; linarith only [hp.2.1]
  have adv : 2*level L m≤level L e := sub_nonneg.mp rp
  have corner : 2*ξ*U (level L e-2*level L m)≤2*b m-b e := by
    rw [levelEq]
    linarith only [clear,wall]
  apply ParametricSlantUpper.upper_root_at ξn rfl _ _ ma.le mn _ adv (half _ rp) (major _ rp) corner
  · unfold level a b; ring
  · unfold level a b; ring
  · unfold b; linarith only [eu.2.2.2]

#print axioms upper_geometry
#print axioms upper_root
end
end ParametricSlantMixed
