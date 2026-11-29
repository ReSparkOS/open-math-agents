"""Search one- and two-marginal inequalities on affine intervals (SciPy)."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp


def intervals(n):
    triples = [(1<<i)|(1<<j)|(1<<k) for i,j,k in combinations(range(n),3) if i+k==2*j]
    return [m for m in range(1,1<<n) if all(m&t!=t for t in triples)]


def search(n):
    sets=intervals(n)
    pairs=list(combinations(range(n),2))
    X=np.array([[(m>>i)&1 for i in range(n)] for m in sets],dtype=np.int8)
    Y=np.array([[int(m & (1<<i)!=0 and m & (1<<j)!=0) for i,j in pairs] for m in sets],dtype=np.int8)
    # Minimise the sum of useful singleton charges, subject to physical
    # inequalities on each pattern and total charge on pairs equal to one.
    d=n+len(pairs)
    primal=linprog([1]*n+[0]*len(pairs),A_ub=np.column_stack((-X,Y)),
            b_ub=np.zeros(len(sets)),A_eq=[[0]*n+[1]*len(pairs)],b_eq=[1],bounds=(None,None))
    weights=[F(float(v)).limit_denominator(1000000) for v in primal.x]
    den=lcm(*[x.denominator for x in weights])
    weights=[int(v*den) for v in weights];sc=weights[:n];pc=weights[n:]
    assert sum(pc)==den>0
    assert all(sum(sc[i] for i in range(n) if m>>i&1)>=sum(v for (i,j),v in zip(pairs,pc) if m>>i&1 and m>>j&1) for m in sets)
    single=linprog([-1]*n,A_ub=X,b_ub=np.ones(len(sets)),bounds=(0,None))
    delta=1/F(float(-single.fun)).limit_denominator(100000)
    print(n,'patterns',len(sets),'singleton',delta,'pair quotient',F(sum(sc),den),'masses',sc,{ij:v for ij,v in zip(pairs,pc) if v})


def export():
    n=9
    sets=[0]+intervals(n)
    xs=[[(t>>i)&1 for t in sets] for i in range(n)]
    ys=[[(t>>i)&(t>>j)&1 for t in sets] for i,j in combinations(range(n),2)]
    data={}
    for k, rows, rhs in [(1,xs,[1/2]*n),(2,xs+ys,[1/3]*n+[1/9]*len(ys))]:
        result=linprog([0]*len(sets),A_eq=rows+[[1]*len(sets)],b_eq=rhs+[1])
        assert result.success
        weights=[F(float(x)).limit_denominator(1000000) for x in result.x]
        if k==2:
            for total in (9,18,27,36,45,54):
                target=np.rint(np.array(rhs+[1])*total)
                fit=milp([0]*len(sets),integrality=np.ones(len(sets)),
                         bounds=Bounds(0,total),
                         constraints=LinearConstraint(rows+[[1]*len(sets)],target,target),
                         options={'time_limit':4})
                if fit.x is not None:
                    weights=[F(round(x),total) for x in fit.x]
                    break
        denominator=lcm(*(w.denominator for w in weights))
        data[str(k)]={"denominator":denominator,"weights":[[hex(t),int(w*denominator)]
                        for t,w in zip(sets,weights) if w]}
    Path(__file__).with_name('phase11_affine_nine.json').write_text(json.dumps(data,indent=2)+'\n')


if __name__=='__main__':
    if sys.argv[1:]==['--export']:
        export()
    else:
        for n in map(int,sys.argv[1:]):search(n)
