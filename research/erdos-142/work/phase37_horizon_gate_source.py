"""Build the widened physical seam predicates, retaining the frozen certificate."""
from pathlib import Path

root=Path(__file__).resolve().parents[1]/'outputs'
s=(root/'HorizonSeamCommon.lean').read_text(encoding='utf-8')
s=s.replace('import JointCornerFrame\nimport SeamPerspectiveRank','import HorizonSeamFrame')
s=s.replace('namespace HorizonSeamFrame','namespace HorizonGateFrame').replace(
    'end HorizonSeamFrame','end HorizonGateFrame')
s=s.replace('def Tag (w : Pt)', '''def s : ℝ := 4043129980003591/6441000000000000
def rho : ℝ := 10009/10000
def Gate (w : Pt) : Prop := s-w.1<w.2 ∧
  rho*(2*b-1-w.1)*(w.1-17/100)<w.2*((1+w.1)/2-17/100)

def Tag (w : Pt)''')
s=s.replace('(741/1000)*(2*b-1-w.1)<w.2','Gate w')
s=s.replace('(741/1000)*(2*b-1-(raw p 0 1).1)<(raw p 0 1).2','Gate (raw p 0 1)')
s=s.replace('simp only [Base, raw, Set.ofPred_and]','simp only [Base,Gate,raw,Set.ofPred_and]')
start=s.index('def b :'); end=s.index('def s :')
s=s[:start]+'''abbrev b := HorizonSeamFrame.b
abbrev c := HorizonSeamFrame.c
abbrev t := HorizonSeamFrame.t
abbrev Base := HorizonSeamFrame.Base

'''+s[end:]
start=s.index('theorem base_box');end=s.index('theorem tag_bounds')
s=s[:start]+'''theorem base_box {w : Pt} (h : Base w) :
    (1/2<w.1 ∧ w.1<b) ∧ ((1/100000000:ℝ)<w.2 ∧ w.2<13/100) :=
  HorizonSeamFrame.base_box h
theorem base_unit {w : Pt} (h : Base w) : unitOpen w := HorizonSeamFrame.base_unit h

theorem base_sum_cap {w : Pt} (h : Base w) :
    w.1+w.2 < 11501129980003591/12882000000000000 := by
  obtain ⟨_,roof,_,slant⟩ := h
  dsimp [HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t] at roof slant
  linarith only [roof,slant]

'''+s[end:]
start=s.index('def den ');end=s.index('theorem level_bounds')
s=s[:start]+'''abbrev den := HorizonSeamFrame.den
abbrev level := HorizonSeamFrame.level
abbrev levelFloor := HorizonSeamFrame.levelFloor

theorem floor_pos : 0<levelFloor := HorizonSeamFrame.floor_pos
theorem measurable_level : Measurable level := HorizonSeamFrame.measurable_level
theorem den_bounds {w : Pt} (hw : Base w) : 33/100 ≤ den w ∧ den w ≤ 66/100 :=
  HorizonSeamFrame.den_bounds hw

'''+s[end:]
s=s.replace('  dsimp [den]\n','  dsimp [den,HorizonSeamFrame.den]\n')
s=s.replace('simp only [Base,Gate,raw,Set.ofPred_and]',
  'simp only [Base,HorizonSeamFrame.Base,Gate,raw,Set.ofPred_and]')
(root/'HorizonGateCommon.lean').write_text(s,encoding='utf-8')

s=(root/'HorizonSeamReturn.lean').read_text(encoding='utf-8')
s=s.replace('import HorizonSeamFrame','import HorizonGateFrame\nimport HorizonSeamReturn',1)
s=s.replace('namespace HorizonSeamFrame','namespace HorizonGateFrame',1).replace(
    'end HorizonSeamFrame','end HorizonGateFrame')
s=s[:s.index('private def Bands')]+'''open private old_bands power from HorizonSeamReturn

'''+s[s.index('private theorem returns'):]
s=s.replace('(741/1000)*(2*b-1-e.1)<e.2) := by','Gate e) := by')
s=s.replace('  have mr := hm.2.2.2\n  have er := he.2.2.2\n  dsimp [b,c,t] at mt mr er mX eX ⊢',
'''  have maxsum := base_sum_cap hm
  dsimp [b,HorizonSeamFrame.b] at mt mX eX ⊢''')
s=s.replace('      dsimp [b] at gate','      have glinear := gate.1\n      dsimp [s] at glinear')
s=s.replace('linarith only [rx,ry,gate,mr,er,mt,sl]','linarith only [rx,ry,sl,maxsum,glinear]')
s=s[:s.index('private theorem power')]+s[s.index('theorem mixed_gain'):]
s=s.replace('dsimp [den,b] at *','dsimp [den,b,HorizonSeamFrame.den,HorizonSeamFrame.b] at *')
start=s.index('  · have xu :');end=s.index('\ntheorem old_new',start)
s=s[:start]+'''  · apply SeamPerspectiveRank.gated_margin (r := 10009/10000) (by norm_num) ee
      (by linarith only [(den_bounds he).1]) upper
      (show (1+e.1)/2-17/100 ≤ den m by dsimp [den,HorizonSeamFrame.den]; linarith only [far])
    exact gate.2.le
'''+s[end:]
(root/'HorizonGateReturn.lean').write_text(s,encoding='utf-8')
