import SlantCutGeometry
import SlantCutUpper

/-! The shifted-pole estimate for actual mixed modular rows. -/
namespace SlantCutUpperReturn
open SlantCutGeometry

theorem high_root {ε η : ℝ} {patch : Pt → Prop} {p e m : Pt} {i j u v : ℤ}
    (hε : 0≤ε) (hη : 0≤η) (hp : P ε p) (he : Q η patch e i j)
    (hm : Q η patch m u v) (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) (upper : 123/112<p.1+p.2) :
    n m*(779/1280-a e) ≤ n e*(779/1280-a m) := by
  obtain ⟨lvl,wall⟩ := mixed_upper hε hη hp he hm odd row upper
  have advance := (mixed_odd hε hη hp he hm odd row).1
  have bp : 0≤b e := by unfold b; linarith only [he.1.1.2.2.2]
  have h := SlantCutUpper.root (base_sum m) (base_sum e) hm.1.2.2.2.1.le
    (hη.trans hm.1.2.1.le) bp advance.le lvl wall
  norm_num1 at h ⊢
  exact h

#print axioms high_root
end SlantCutUpperReturn
