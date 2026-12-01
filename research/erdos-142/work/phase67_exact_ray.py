import json, sys
from pathlib import Path
sys.path.insert(0,str(Path('outputs').resolve()))
from seam_height_range import F, instance, grid_points, read_trapezoids
import z3
n=96 if '--hinge' in sys.argv else 54
_,keys,rows=instance(n,True,True,hard=True)
suffix='_hinge' if n==96 else ''
raw=json.loads(Path(f'work/phase66_ray_{n}_outer0_True{suffix}.json').read_text())
values=[z3.Real(f'w{i}') for i in range(len(raw))]
eq=z3.SolverFor('QF_LRA')
balances={}
for (row,idx,coef,c,_),w in zip(raw,values):
    if row<len(rows): eq.add(w>=0)
    for j,t in zip(idx,coef):
        balances[j]=balances.get(j,0)+t*w
extra=z3.Real('extra')
if n==96:
    eq.add(extra>=0)
    k=len(keys)+3
    balances[k]=balances.get(k,0)+extra
else:eq.add(extra==0)
for expr in balances.values(): eq.add(expr==0)
eq.add(sum(w*c for w,(_,_,_,c,_) in zip(values,raw))==1)
assert eq.check()==z3.sat
sol=eq.model()
result=[]
for w,r in zip(values,raw):
    t=sol.eval(w); wf=F(t.numerator_as_long(),t.denominator_as_long())
    if wf: result.append((r[0],str(wf)))
nonneg=sol.eval(extra)
extra0=str(F(nonneg.numerator_as_long(),nonneg.denominator_as_long()))
name='seam_first_cell_dual' if n==54 else 'seam_fixed_hinge_dual'
Path('outputs/'+name+'.json').write_text(json.dumps(dict(n=n,weights=result,extra=extra0),separators=(',',':'))+'\n')
print(len(result),'weights',len(rows),'inequalities')
