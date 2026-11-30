"""Joint relocation of the odd vertex and the zero crop before the rising seam.

Fractions only. Runs the independent polygon separation and charges all removed
cells by enclosing polygons. Frozen Lean mass modules are unchanged.
"""
from fractions import Fraction as F
import phase37_tilted_retune as retune
from phase37_seams import D
from torus_polygons import cut, area

def evaluate(k,c,t):
    orig=retune.SITES
    b=retune.A+retune.R/2+k/2
    newx=max(retune.L/2+D,b-F(1,2))
    support=min(2*x+y for x,y in orig[5])
    new=orig[:10]+[q for old in orig[10:] if (q:=cut(old,[(1,0,newx)]))]
    new[5]=cut(orig[5],[(2,1,support+k)])
    loss5=area(orig[5])-area(new[5])
    assert loss5==k/F(365)+k**2/2
    zero_charge=sum(area(q)-area(cut(q,[(1,0,newx)])) for q in orig[10:])
    retune.SITES=new
    try:
        status=retune.test(b,c,t,slanted=True)
    finally:
        retune.SITES=orig
    assert status==('pass',),status
    total,added,bottom=retune.mass(b,c,t,slanted=True)
    # A marginally larger bottom triangle permits the open-cell area convention.
    margin=F(1,10**17)*(1-c)**2/2
    floor,coefficient=retune.bracket(total-margin-loss5-zero_charge)
    print('incremental notch, zero abscissa, b, c, t:',k,newx,b,c,t)
    print('extra notch cost',loss5,'extra zero cost upper',zero_charge)
    print('net area floor, coefficient upper:',floor,coefficient)
    print('all wrapped old-old + mixed and physical separation checks passed')
    return floor,coefficient

if __name__=='__main__':
    x,_=evaluate(F(7,1000),F(201,313),F(61,419))
    assert x>F('0.2979009675')
    y,_=evaluate(F(3,250),F(9,14),F(73,477))
    assert y>F('0.29791247069639')
