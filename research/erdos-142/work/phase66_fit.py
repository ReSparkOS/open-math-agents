from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path('outputs').resolve()))
from seam_height_range import instance,grid_points,read_trapezoids
import highspy as hh
import numpy as np

def model(n,mode,hard=False,hinge=None,save=False,spline=None):
    pts=grid_points(n,F(3,10),F(83,160))
    count,keys,rows=instance(n,True,True,hard=hard)
    ids={k:i for i,k in enumerate(keys)}
    old=read_trapezoids('HorizonCornerBase.lean')
    new=read_trapezoids('SeamPoleMass.lean')
    cells={'outer0':new[:1],'outer':new,'all':new+old}[mode]
    N=len(keys)+3*len(cells)+(hinge is not None)
    if spline is not None:
        l,r,a,b,c,d=cells[0]
        levels=set()
        for (i,j),(ix,iy) in pts.items():
            x=(F(3,10)+F(i,n))%1;y=(F(83,160)+F(j,n))%1
            if l<x<r and a*x+b<y<c*x+d: levels.add(spline[0]*ix+spline[1]*iy)
        levels=sorted(levels); loc={v:N+k for k,v in enumerate(levels)};N+=len(levels)
    starts=[];inds=[];vals=[];lower=[];upper=[]
    def add(co,l,u):
        d={}
        for i,v in co:d[i]=d.get(i,0)+v
        starts.append(len(inds));lower.append(l);upper.append(u)
        for i,v in d.items():
            if v:inds.append(i);vals.append(v)
    for m,a,b,c in rows:add([(a,1),(b,1),(m,-2)],c,hh.kHighsInf)
    if spline is not None:
        for x,y,z in zip(levels,levels[1:],levels[2:]):
            add([(loc[x],z-y),(loc[y],x-z),(loc[z],y-x)],0,hh.kHighsInf)
    for k,(l,r,a,b,c,d) in enumerate(cells):
        start=len(keys)+3*k
        for (i,j),(ix,iy) in pts.items():
            x=(F(3,10)+F(i,n))%1;y=(F(83,160)+F(j,n))%1
            if l<x<r and a*x+b<y<c*x+d and (k<len(new) or F(13,50)*(x-F(191,300))<y):
                eq=[(ids[2*i%n,2*j%n],1),(start,-ix),(start+1,-iy),(start+2,-1)]
                if hinge is not None and k==0:
                    a0,b0,c0=hinge
                    eq.append((N-1,-max(0,a0*ix+b0*iy-c0)))
                if spline is not None and k==0:eq.append((loc[spline[0]*ix+spline[1]*iy],-1))
                add(eq,0,0)
    lp=hh.Highs();lp.setOptionValue('output_flag',False)
    low=np.full(N,-hh.kHighsInf)
    if hinge is not None:low[-1]=0
    lp.addVars(N,low,np.full(N,hh.kHighsInf))
    lp.addRows(len(lower),lower,upper,len(inds),starts,inds,vals)
    lp.run()
    print(n,mode,hinge,spline,lp.modelStatusToString(lp.getModelStatus()),flush=True)
    if save and lp.getModelStatus()==hh.HighsModelStatus.kOptimal:
        import z3,json
        z=[z3.Real('z'+str(i)) for i in range(N)]
        e=z3.SolverFor('QF_LRA');basis=lp.getBasis()
        for j,status in enumerate(basis.col_status):
            if status!=hh.HighsBasisStatus.kBasic:e.add(z[j]==0)
        for i,status in enumerate(basis.row_status):
            if status==hh.HighsBasisStatus.kBasic:continue
            end=starts[i+1] if i+1<len(starts) else len(inds)
            e.add(sum(vals[t]*z[inds[t]] for t in range(starts[i],end))==lower[i])
        assert e.check()==z3.sat
        zs=e.model()
        nums=[F(zs.eval(t,model_completion=True).numerator_as_long(),zs.eval(t).denominator_as_long()) for t in z]
        from math import lcm
        den=lcm(*(t.denominator for t in nums)); ints=[int(t*den) for t in nums]
        for i,lo in enumerate(lower):
            end=starts[i+1] if i+1<len(starts) else len(inds)
            val=sum(vals[t]*ints[inds[t]] for t in range(starts[i],end))
            assert val>=den*lo and (upper[i]==hh.kHighsInf or val==den*lo)
        assert nums[-1]>=0
        Path(f'work/phase67_hinge_{n}.json').write_text(json.dumps(dict(n=n,hinge=hinge,values=list(map(str,nums))),separators=(',',':')))
        print('exact',n,flush=True)
    if lp.getModelStatus()==hh.HighsModelStatus.kInfeasible and (hinge is None or save) and spline is None:
        ok,exists,ray=lp.getDualRay()
        involved=np.flatnonzero(abs(ray)>1e-9)
        print('sparse ray',len(involved),flush=True)
        import json
        cert=[]
        for i in involved:
            l=starts[i];r=starts[i+1] if i+1<len(starts) else len(inds)
            cert.append([int(i),inds[l:r],vals[l:r],lower[i],str(F(float(ray[i])).limit_denominator(10**6))])
        suffix='_hinge' if hinge is not None else ''
        Path(f'work/phase66_ray_{n}_{mode}_{hard}{suffix}.json').write_text(json.dumps(cert))
if __name__=='__main__':
    for n in [16,24,32,48]:
        for mode in ['outer0','outer','all']:model(n,mode,'--hard' in sys.argv)
