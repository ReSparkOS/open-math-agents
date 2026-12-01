from phase66_fit import F, instance, grid_points, read_trapezoids, np, hh, sys
from pathlib import Path
import json
def run(n,allcells,save=False):
    _,keys,rows=instance(n,True,True,hard=True)
    pts=grid_points(n,F(3,10),F(83,160))
    ids={k:i for i,k in enumerate(keys)}
    old=read_trapezoids('HorizonCornerBase.lean');new=read_trapezoids('SeamPoleMass.lean')
    cells=new+old if allcells else new[:1]
    base=len(keys); starts=[];indices=[];coefs=[];costs=[]
    def add(terms,r):
        d={}
        for j,t in terms:d[j]=d.get(j,0)+t
        starts.append(len(indices));costs.append(r)
        for j,t in d.items():
            if t:indices.append(j);coefs.append(t)
    for m,a,b,c in rows:add([(a,1),(b,1),(m,-2)],c)
    for cell,(l,r,a,b,c,d) in enumerate(cells):
        group=[]
        for (i,j),(ix,iy) in pts.items():
            x=(F(3,10)+F(i,n))%1;y=(F(83,160)+F(j,n))%1
            if l<x<r and a*x+b<y<c*x+d and (cell<len(new) or F(13,50)*(x-F(191,300))<y):
                group.append((ids[2*i%n,2*j%n],ix,iy))
        for h,x,y in group:
            for v,z,w in group:
                if v!=h:add([(v,1),(h,-1),(base,x-z),(base+1,y-w)],0)
            base+=2
    lp=hh.Highs();lp.setOptionValue('output_flag',False)
    lp.addVars(base,np.full(base,-hh.kHighsInf),np.full(base,hh.kHighsInf))
    lp.addRows(len(costs),costs,np.full(len(costs),hh.kHighsInf),len(indices),starts,indices,coefs)
    lp.run()
    print('convex',n,allcells,len(rows),len(costs),lp.modelStatusToString(lp.getModelStatus()),flush=True)
    if save and lp.getModelStatus()==hh.HighsModelStatus.kOptimal:
        import z3
        import math
        basis=lp.getBasis();vs=[z3.Real(f'x{j}') for j in range(base)]
        eq=z3.SolverFor('QF_LRA')
        for j,s in enumerate(basis.col_status):
            if s!=hh.HighsBasisStatus.kBasic:eq.add(vs[j]==0)
        for i,s in enumerate(basis.row_status):
            if s!=hh.HighsBasisStatus.kBasic:
                end=starts[i+1] if i+1<len(starts) else len(indices)
                eq.add(sum(t*vs[j] for j,t in zip(indices[starts[i]:end],coefs[starts[i]:end]))==costs[i])
        assert eq.check()==z3.sat
        sol=eq.model()
        exact=[]
        for t in vs:
            w=sol.eval(t,model_completion=True)
            exact.append(F(w.numerator_as_long(),w.denominator_as_long()))
        den=math.lcm(*(t.denominator for t in exact));ints=[int(v*den) for v in exact]
        for i,rhs in enumerate(costs):
            end=starts[i+1] if i+1<len(starts) else len(indices)
            assert sum(ints[indices[t]]*coefs[t] for t in range(starts[i],end))>=rhs*den
        Path(f'work/phase67_convex_score_{n}.json').write_text(json.dumps(dict(n=n,v=list(map(str,exact))),separators=(',',':')))
        print('exact convex score',n,flush=True)
    if lp.getModelStatus()==hh.HighsModelStatus.kInfeasible:
        _,exists,ray=lp.getDualRay()
        involved=np.flatnonzero(abs(ray)>1e-9)
        result=[]
        for i in involved:
            l=starts[i];r=starts[i+1] if i+1<len(starts) else len(indices)
            result.append([int(i),indices[l:r],coefs[l:r],costs[i],str(float(ray[i]))])
        Path(f'work/phase67_convex_ray_{n}_{allcells}.json').write_text(json.dumps(result))
        print('convex ray length',len(involved),flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        run(n,True,True)
