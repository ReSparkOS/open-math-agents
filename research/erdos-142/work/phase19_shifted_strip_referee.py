"""Uniform exact LRA/LIA checks on moved EHPS levels and a full one-bit strip.

Install z3-solver or use the vendored workspace copy. No discretization.
"""
from fractions import Fraction as F
from itertools import product
from phase19_old_level_rows import row, z3


HALF=F(1,2)
H=F(1,4)


def geometry(lo,hi):
    t,eps,eta=z3.Reals("shift split_gap bottom_trim")
    c=F(31,24)+t
    low=F(2,3)+t
    cut=F(7,6)+t
    L=3-2*c
    common=[t>=lo,t<=hi,eps>0,eps<F(1,120),eta>0,eta<H]
    tags=((1,0),(0,1),(0,0))
    checked={}

    def prove(name, predicates, forbidden):
        solver=z3.Solver()
        solver.add(*common,*predicates,forbidden)
        status=solver.check()
        if status != z3.unsat:
            raise AssertionError((name,status,solver.model() if status==z3.sat else None))
        checked[name]=checked.get(name,0)+1

    def ptuple(s):
        return z3.Reals(s+"x "+s+"y")

    def old(p):
        x,y=p
        s=x+y
        return z3.And(x>0,x<1,y>0,y<1,s<c,
            z3.Or(z3.And(x>HALF,s>low,s<cut),
                  z3.And(x>HALF,y<HALF,s>cut+eps),
                  z3.And(x<HALF,y>HALF,s>cut+eps,s+x>F(3,2)+eps)))

    def newbase(p):
        a,b=p
        n=L-a-b
        return z3.And(a>0,b>0,n>eta,n<H)

    def lift(p,tag):
        return [(1-z+i)/2 for z,i in zip(p,tag)]

    def mid(x,y,z):
        k,j=z3.Ints('carry_x carry_y')
        return z3.And(*(xx+zz==2*yy+ii for xx,yy,zz,ii in zip(x,y,z,(k,j))))

    p,q=ptuple("p"),ptuple("q")
    e,m,f=(ptuple(n) for n in ("e","m","f"))
    en,mn=L-sum(e),L-sum(m)
    for et in tags:
        prove('disjoint',[old(p),newbase(e)],z3.And(*(x==y for x,y in zip(p,lift(e,et)))))
        for mt in tags:
            # The midpoint tag can change the carry by an integer only.
            mpt=lift(m,mt)
            if et==(0,0):
                prove('old-old-new',[old(p),old(q),newbase(m)],mid(p,mpt,q))
            preds=[old(p),newbase(e),newbase(m),mid(p,mpt,lift(e,et))]
            if et==(0,0):
                prove('zero-return',preds,z3.Not(z3.And(m[0]<e[0]/2,sum(p)<cut)))
            else:
                prove('odd-return',preds,z3.Not(z3.And(en>2*mn,e[1]<2*m[1],sum(p)>cut)))
            for ft in tags:
                prove('all-new',[newbase(e),newbase(m),newbase(f),
                      mid(lift(e,et),mpt,lift(f,ft))],
                      z3.Not(z3.And(et==ft,e[0]+f[0]==2*m[0],e[1]+f[1]==2*m[1])))
    primary,secondary=row(t,eps,common)
    assert primary==(z3.unsat,None) and secondary==[],(primary,secondary)
    print('shift interval',lo,hi,'gap 0<epsilon<1/120, 0<eta<1/4')
    print('old primary/secondary tests: 25 clear')
    print('all new/old geometric counterexample tests unsat:',checked)


if __name__=="__main__":
    geometry(-F(1,32),F(1,32))
