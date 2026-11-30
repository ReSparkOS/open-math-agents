"""Generate the final two-layer transfer and the frozen integer statement."""
from pathlib import Path
from fractions import Fraction
from decimal import Decimal, localcontext

out=Path(__file__).resolve().parent.parent/'outputs'
def source(stem):
    return (out/(stem+'.lean')).read_text('utf8')
def save(stem,text):
    (out/(stem+'.lean')).write_text(text,encoding='utf8')

s=source('IteratedTopPatch').replace('import TopPatchTransfer','import ConvexPatchTransfer')
s=s.replace('IteratedTopPatch','IteratedConvexPatch').replace('second : TopPatchTransfer.Geometry','second : ConvexPatchTransfer.Geometry').replace('exact TopPatchTransfer.transfer second','exact ConvexPatchTransfer.transfer second')
save('IteratedConvexPatch',s)

theta=Fraction(298854860472607,10**15)
with localcontext() as ctx:
    ctx.prec=80
    log2rate=(Decimal(theta.denominator)/Decimal(theta.numerator)).ln()/Decimal(2).ln()
    scaled=2*log2rate.sqrt()*Decimal(10)**16
    l=Decimal(int(scaled)).scaleb(-16)
    u=Decimal(int(scaled)+1).scaleb(-16)
assert str(u)=='2.6400629450354889'
s=source('RisingSeamCoefficient').replace('RisingSeam','HorizonSeam').replace('rising seam','perspective seam').replace('2978391559961351/10000000000000000',str(theta))
s=s.replace('2.6437811269672266',str(l)).replace('2.6437811269672267',str(u))
s=s.replace('478391559961351/5478391559961351',str((4*theta-1)/(4*theta+1)))
save('HorizonSeamCoefficient',s)
s=source('RisingSeamHeadline').replace('RisingSeam','HorizonSeam').replace('JointCorner','HorizonCorner')
s=s.replace('IteratedTopPatch','IteratedConvexPatch').replace('TopPatchTransfer.Geometry','ConvexPatchTransfer.Geometry')
s=s.replace('(fun p => p∈newWitness) (1/100000000) where','(fun p => p∈newWitness) HorizonSeamFrame.levelFloor where')
s=s.replace('v := fun p => (basePoint p).2','v := fun p => HorizonSeamFrame.level (basePoint p)').replace('measurable_snd.comp','HorizonSeamFrame.measurable_level.comp')
a=s.index('  level_bounds :=');b=s.index('  old_old :=',a)
s=s[:a]+'''  level_bounds := fun _ hp => HorizonSeamFrame.level_bounds (in_patch hp)
  positive := HorizonSeamFrame.floor_pos
'''+s[b:]
s=s.replace('2.6437811269672267',str(u)).replace('A sloping cut and three position-dependent lifts','A retuned inner tile and a convex perspective height')
save('HorizonSeamHeadline',s)

