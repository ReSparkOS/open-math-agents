from pathlib import Path
import sys,json
sys.path.insert(0,str(Path('outputs').resolve()))
from seam_anchor_mesh import F,anchor_instance,check
from seam_height_range import policy_estimate
import numpy as np
import z3

def solve(n):
    count,keys,rows,idx=anchor_instance(n,True,False)
    m,a,b=(np.array([r[j] for r in rows]) for j in range(3))
    cost=np.array([float(r[3]) for r in rows])
    approx=policy_estimate(len(keys),(m,a,b,cost))
    v=[z3.Real(f'v{i}') for i in range(len(keys))]
    order=np.argsort(-((cost+approx[a]+approx[b])/2-approx[m]))
    pick={}
    for j in order:
        if m[j] not in pick:pick[m[j]]=int(j)
    from math import lcm
    denom=lcm(*(r[3].denominator for r in rows))
    cints=[int(t[3]*denom) for t in rows]
    for step in range(200):
        eq=z3.SolverFor('QF_LRA')
        for i,h in enumerate(v):
            if i in pick:
                _,a,b,c=rows[pick[i]]
                eq.add(2*h==v[a]+v[b]+cints[pick[i]])
            else:eq.add(h==0)
        assert eq.check()==z3.sat
        sol=eq.model();exact=[]
        for val in v:
            t=sol.eval(val)
            exact.append(F(t.numerator_as_long(),t.denominator_as_long()))
        scale=lcm(*(t.denominator for t in exact))
        z=[int(t*scale) for t in exact]
        improvements={}
        for j,(m,a,b,_) in enumerate(rows):
            err=z[a]+z[b]+cints[j]*scale-2*z[m]
            if err>0 and (m not in improvements or err>improvements[m][0]):
                improvements[m]=(err,j)
        if not improvements:
            rec=dict(n=n,v=[str(t/denom) for t in exact])
            print('exact',n,check(rec),flush=True)
            return rec
        pick.update({i:j for i,(_,j) in improvements.items()})
    raise ValueError('unresolved policy improvement')

data=[]
for n in map(int,sys.argv[1:]):
    data.append(solve(n))
    Path('outputs/seam_anchor_mesh_scores.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
