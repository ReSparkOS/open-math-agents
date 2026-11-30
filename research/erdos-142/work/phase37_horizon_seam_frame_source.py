"""Regenerate the Horizon seam's position, rank and measurability module."""
from pathlib import Path
root=Path(__file__).resolve().parents[1]/'outputs'
s=(root/'RisingSeamFrame.lean').read_text(encoding='utf-8')
s=s.replace('import JointCornerMass','import SeamPerspectiveRank')
s=s.replace('namespace RisingSeamFrame','namespace HorizonSeamFrame').replace(
    'end RisingSeamFrame','end HorizonSeamFrame')
s=s.replace('4321967500001358019/5432076000000000000','62995820000019/76000000000000')
s=s.replace('293/457','191/300').replace('5/37','13/50')
s=s.replace('4*b-2<2*w.1+w.2','(741/1000)*(2*b-1-w.1)<w.2')
s=s.replace('4*b-2<2*(raw p 0 1).1+(raw p 0 1).2','(741/1000)*(2*b-1-(raw p 0 1).1)<(raw p 0 1).2')
s=s.replace('w.2<1/15','w.2<13/100')
s=s[:s.index('def Old (p')]+s[s.index('theorem base_box'):]
s=s[:s.index('theorem old_unit')]+s[s.index('private def raw'):]
s=s.replace('theorem all_new {','theorem all_new_coords {')
s=s.replace('    level (basePoint x)+level (basePoint z)=2*level (basePoint y) ∧\n','')
s=s.replace('exact ⟨sx,by linarith only [sy],by dsimp [level]; linarith only [sy],',
            'exact ⟨sx,by linarith only [sy],')
s=s[:s.index('#print axioms all_new')]+'''def den (w : Pt) : ℝ := w.1-17/100
def level (w : Pt) : ℝ := SeamPerspectiveRank.rank 10000 w.2 (den w)
def levelFloor : ℝ := (33/100)*((1/100000000)/(66/100))^10000

theorem floor_pos : 0<levelFloor := by unfold levelFloor; positivity

theorem measurable_level : Measurable level := by
  apply SeamPerspectiveRank.measurable_rank _ measurable_snd
  unfold den
  fun_prop

theorem den_bounds {w : Pt} (hw : Base w) : 33/100 ≤ den w ∧ den w ≤ 66/100 := by
  obtain ⟨⟨l,h⟩,_⟩ := base_box hw
  dsimp [den,b] at *
  exact ⟨by linarith,by linarith⟩

theorem level_bounds {p : Pt} (hp : Patch p) :
    levelFloor ≤ level (basePoint p) ∧ level (basePoint p) ≤ 1 := by
  have h := patch_base hp
  obtain ⟨⟨_,_⟩,y,Y⟩ := base_box h
  obtain ⟨l,r⟩ := den_bounds h
  apply SeamPerspectiveRank.bounds _ (by norm_num) y.le (by norm_num) l r (by linarith) (by norm_num)

theorem all_new {x y z : Pt} (hx : Patch x) (hy : Patch y) (hz : Patch z)
    (r : ModRow x y z) :
    (basePoint x).1+(basePoint z).1=2*(basePoint y).1 ∧
    (basePoint x).2+(basePoint z).2=2*(basePoint y).2 ∧
    2*level (basePoint y) ≤ level (basePoint x)+level (basePoint z) ∧
    chord x z=chord (basePoint x) (basePoint z)/4 := by
  obtain ⟨ux,uy,ch⟩ := all_new_coords hx hy hz r
  refine ⟨ux,uy,?_,ch⟩
  apply SeamPerspectiveRank.midpoint 10000
    (base_unit (patch_base hx)).2.2.1.le (base_unit (patch_base hz)).2.2.1.le
    (by linarith only [(den_bounds (patch_base hx)).1])
    (by linarith only [(den_bounds (patch_base hz)).1]) uy
  dsimp [den]
  linarith only [ux]

#print axioms all_new
#print axioms measurable_patch
#print axioms level_bounds
end
end HorizonSeamFrame
'''
(root/'HorizonSeamCommon.lean').write_text(s,encoding='utf-8')
