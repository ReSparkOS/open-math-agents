"""Regenerate preferred physical frame and nine-cell coverage proof from the capped construction."""
from fractions import Fraction as F
from pathlib import Path
from phase36_joint_ridge import data, E

root=Path(__file__).resolve().parents[1]
out=root/'outputs'
L,delta,h,D=F(153,265),F(35,702),F(1,365),F(9,848)
_,_,_,A,C,_,_=data(L,delta,h,D)
min5=F(7,4)-L/2+E/2

def template(module):
    return (out/f'CappedCorner{module}.lean').read_text('utf-8-sig').replace(
        'CappedCorner','JointCorner').replace('RetunedRidgeBase','JointCornerBase').replace(
        'RidgeParameters.Data','JointRidgeParameters.Data')

frame=template('Frame').replace('import RidgeTile','import JointRidgeTile')
for a,b in [('505/639',A),('1/220',D),('2869/500000',C),('371/1278',L/2),('79/1000',F(77,1000))]:
    frame=frame.replace(a,str(b))
frame=frame.replace('1/2<p.2 ∨ X+D<p.1)','1/2<p.2 ∨ X+D<p.1) ∧\n  '
                    f'(1/2<p.1 ∨ p.1+p.2≤{(3-L)/2} ∨ {min5+h}≤2*p.1+p.2)')
hull=template('Hull').replace('⟨orig,cut⟩','⟨orig,cut,notch⟩')
hull=hull.replace('· use 5\n        try simp','· use 5\n        dsimp [lift] at notch\n'
                  '        push_cast at notch\n        rcases notch with no | no | kept <;>\n          try simp')
start=hull.index('        rcases notch')
end=hull.index('      · rcases shoulder',start)
hull=hull[:start]+hull[start:end].replace('        dsimp [OldHull','        all_goals dsimp [OldHull').replace(
    '        refine ⟨','        all_goals refine ⟨')+hull[end:]
for label,src in [('Frame',frame),('Hull',hull)]:
    path=out/f'JointCorner{label}.lean'
    path.write_text(src,encoding='utf8')
