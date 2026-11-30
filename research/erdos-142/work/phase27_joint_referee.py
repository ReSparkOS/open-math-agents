from fractions import Fraction as Q
from dataclasses import dataclass
from phase23_slant_parameter_certificate import check_rows, measure as base_measure,z3,logrange
from phase23_piecewise_slant import Slants
from math import isqrt

@dataclass(frozen=True)
class Candidate:
    d: Q; L: Q; xi: Q; anchor: Q; cut: Q
    eps: Q = Q(1,10**9)

    @property
    def mu(self):
        m=self.L-self.xi-Q(1,2)
        return m/(2*m+self.anchor)**2

    @property
    def lam(self):
        m=self.L-self.xi-Q(1,2)
        return (m+self.anchor)/(2*m+self.anchor)-self.mu*self.anchor

    def derive(self):
        d,L,X,e=self.d,self.L,self.xi,self.eps
        A=Q(3,4)-d/2;B=A+Q(1,2);c=(3-L)/2
        h=L-d;T=B-1;D=Q(1,2)-h
        v=min((d-T)/2,D/2);H=h+v;K=(H-D)/2
        C0=L-X
        g=1-2*X*self.mu
        baseline=T+X*(self.lam+2*self.mu*(c-B))
        start=baseline-g*self.cut
        assert Q(1,6)<=d<Q(1,2) and Q(1,2)<L<1
        assert 0<e<Q(1,48) and X>0 and Q(1,2)<C0<=C0+e<1
        assert 0<g<1 and 0<start<start+g*v<L-H<Q(1,4)
        assert e<(h-D)/2<K<L-Q(1,2) and 0<h<H<Q(1,2)
        assert Q(1,2)<A<1<B and B+e<c<Q(3,2)
        assert g*self.cut < A-Q(1,2) and self.cut<B-A
        return A,B,c,h,T,D,H,K,g,start,C0

class Profile(Slants):
    def __init__(self,t):
        self.tile=t; self.old_gap=t.eps;self.old_gap_factor=1
        self.L,self.xi=t.L,t.xi
        A,B,self.c,self.h,self.T,self.D,self.H,K,g,start,C0=t.derive()
        self.tangents=[(t.lam,t.mu)]
        self.slants=[(start,g)]

def run(cand,mesh=4096):
    A,B,c,h,T,D,H,K,g,start,C0=cand.derive()
    pro=Profile(cand)
    pro.verify_old_width()
    gap=g*cand.cut
    def keep(x,s):return x-Q(1,2)+g*(s-A)>gap
    counts=check_rows(cand,pro,keep)
    assert sum(counts.values())==211
    lo,hi,_,_,k=base_measure(cand,mesh,pro)
    lo-=g*cand.cut**2/2
    hi-=g*cand.cut**2/2
    scale=10**12
    lb=Q((lo*scale).__floor__(),scale)
    ub=Q((hi*scale).__ceil__(),scale)
    coeff=isqrt((scale**2*4*logrange(1/lb)[1]/logrange(Q(2))[0]).__floor__())+1
    print('params',cand,'g',g,'delta',gap)
    print('net area numerator over 10^12:',int(lb*scale),int(ub*scale))
    print('coefficient upper numerator over 10^12:',coeff,'amplification exponent:',k)
    return lb,ub
if __name__=='__main__':
 import sys
 defaults=['13/40','47/80','1/90','2/13','5/114']
 vals=list(map(Q,sys.argv[1:] or defaults));print(run(Candidate(*vals)))
