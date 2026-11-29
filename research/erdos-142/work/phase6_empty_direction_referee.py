"""Exact independent verification of the (2,-3) empty-band obstruction.

Fourier--Motzkin elimination checks the claims on the full real polyhedra,
including open faces. No grid sampling or external packages are used.
"""
from fractions import Fraction as F
from functools import reduce
from math import gcd,lcm


# Affine forms in (u,v,epsilon,t,d) with d=1/q, constant term last.
class Form(tuple):
    def __add__(self,y):
        if not isinstance(y,Form):y=const(y)
        return Form(x+b for x,b in zip(self,y))
    __radd__=__add__
    def __neg__(self):return Form(-x for x in self)
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return y+(-self)
    def __mul__(self,y):return Form(x*y for x in self)
    __rmul__=__mul__
    def __truediv__(self,y):return self*F(1,y)


def const(k):return Form([0]*5+[F(k)])


def impossible(rows):
    def simplify(clauses):
        result={}
        for a,strict in clauses:
            if not any(a[:-1]):
                if a[-1]<0 or (a[-1]==0 and strict):return None
                continue
            denominator=lcm(*(F(x).denominator for x in a))
            integers=tuple(int(x*denominator) for x in a)
            factor=reduce(gcd,map(abs,integers))
            key=tuple(x//factor for x in integers)
            result[key]=result.get(key,False) or strict
        return list(result.items())
    for _ in range(5):
        rows=simplify(rows)
        if rows is None:return True
        left=[(a,i) for a,i in rows if a[0]>0]
        right=[(b,j) for b,j in rows if b[0]<0]
        rows=[(a[1:],i) for a,i in rows if a[0]==0]
        for a,i in left:
            for b,j in right:
                rows.append((tuple(a[0]*y-b[0]*x for x,y in zip(a[1:],b[1:])),i or j))
    return simplify(rows) is None


def bounds(x,lo,hi,open_lo=True,open_hi=True):
    return [(x-lo,open_lo),(hi-x,open_hi)]


U,V,E,T,D=(Form(int(i==j) for i in range(6)) for j in range(5))
S=U+V
H=F(1,2); Q=F(1,4); A=F(2,5); B=F(71,100); J=F(1,20)
left=H-S-E
right=H+U/2
klo=Q-S
khi=Q+U/2
hhi=Q-(S+E)/2
domain=[(U,True),(V,True),(F(1,60)-S,True),(E,False),(S-E,True),
        (D,True),(F(1,200)-D,False),(S-E-2*D,True)]
checks=0


def prove(hypotheses,conclusions):
    global checks
    facts=domain+hypotheses
    assert not impossible(facts)
    for z,strict in conclusions:
        if not isinstance(z,Form):z=const(z)
        assert impossible(facts+[(-z,not strict)]),(hypotheses,z,strict)
        checks+=1


def main():
    # On K, the first coordinate is unchanged and the second wraps down once.
    x=H-U+2*T
    y=F(7,6)-V-3*T
    prove(bounds(T,klo,khi),bounds(x,H,1)+bounds(y,0,H)
          +bounds(x+y,F(7,6)+E,F(17,12)))
    # Both longer intervals use one forward wrap in x and two backward in y.
    x=2*T-H-U
    y=F(13,6)-V-3*T
    prove(bounds(T,A,left,False,True),bounds(x,0,H)+bounds(y,H,1)
          +bounds(x+y,F(7,6)+E,F(17,12))+[(2*x+y-F(3,2)-E,True)])
    prove(bounds(T,right,B,True,False),bounds(x,H,1)+bounds(y,0,1)
          +bounds(x+y,F(2,3),F(7,6)))

    # The h-search interval is wider than one grid step. Check neighbor
    # membership for sites 0,h,A,B and for the sites closest to the gap.
    prove([],[(hhi-klo-D,True)])
    prove(bounds(T,klo,hhi),bounds(T,klo,khi)+bounds(2*T,A,left)
          +bounds(2*A-T,right,B))
    prove([],bounds(F(45,100),A,left)+bounds(F(55,100),right,B)
          +bounds(2*B-1,A,left))
    for adjacent in (bounds(T,left-D,left,False,True),
                     bounds(T,right,right+D,True,False)):
        prove(adjacent,bounds(T-J,A,left)+bounds(T+J,right,B))
    # All named rational sites are q-grid elements when q is divisible by 100.
    # Endpoint rows in T, before applying the injective primitive line map.
    assert F(45,100)+F(55,100)==1
    assert 2*B-1==F(42,100)
    assert all(100*val==int(100*val) for val in (A,B,J,F(42,100),F(45,100),F(55,100)))
    print('PASS',checks,'exact affine implications; 0 <= epsilon < u+v < 1/60')


if __name__=='__main__':
    main()
