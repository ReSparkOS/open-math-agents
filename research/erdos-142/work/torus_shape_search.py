"""Search a deformation of the three-polygon torus template.

The numerical objective is for discovery only. The separation test uses the
edge normals of all three polygons; any candidate needs an exact recheck.
"""
import itertools
import numpy as np
from scipy.optimize import minimize


def polygons(a):
    # Slopes e and f tilt the bottom/top of the high-a column together,
    # and the two upper sum cutoffs separately. The remaining boundaries
    # ensure the folded-coordinate inequality at nearly equal levels.
    t,u,l,v,w,e,f,g = a
    box = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1)]
    bottom = (1-e,1,t-e*.6)
    strip_top = (-1+e,-1,-u+e*.6)
    return [box+[(1,0,.5),(0,-1,-.5),bottom,(-1+f,-1,-v+f*.9)],
            box+[(1,0,.5),(0,1,.5),bottom,strip_top],
            box+[(-1,0,-.5),(0,1,.5),(1,1,l),(-1+g,-1,-w+g*.4),(2,1,1.5)]]


def vertices(cs):
    points = [(0.,0.),(1.,0.),(1.,1.),(0.,1.)]
    for a,b,c in cs[4:]:
        nxt=[]
        for x,y in zip(points,points[1:]+points[:1]):
            fx=a*x[0]+b*x[1]-c
            fy=a*y[0]+b*y[1]-c
            if fx>=0:
                nxt.append(x)
            if fx*fy<0:
                q=fx/(fx-fy)
                nxt.append((x[0]+q*(y[0]-x[0]),x[1]+q*(y[1]-x[1])))
        points=nxt
    return np.asarray(points)


base=np.array([2/3,7/6,7/6,17/12,17/12,0,0,0])
triples=np.array([(i,j,k,h) for i,k in itertools.combinations_with_replacement(range(3),2)
                  for j in range(3) for h in range(3)]).T
shifts=np.array([(1,0),(0,1),(1,1)])


def evaluate(params):
    poly=polygons(params)
    pts=[vertices(cs) for cs in poly]
    if any(len(p)<3 for p in pts):
        return 0.,np.ones(55)
    area=0.
    for p in pts:
        area+=(p[:,0]@np.roll(p[:,1],-1)-p[:,1]@np.roll(p[:,0],-1))/2
    t,u,l,v,w,e,f,g=params
    normals=np.array([(1,0),(0,1),(1-e,1),(1-f,1),(1-g,1),(1,1),(2,1)])
    projections=[p@normals.T for p in pts]
    lo=np.array([a.min(axis=0) for a in projections])
    hi=np.array([a.max(axis=0) for a in projections])
    i,j,k,h=triples
    shift=(shifts@normals.T)[h]
    no_separation=np.minimum(hi[i]+hi[k]+shift-2*lo[j],2*hi[j]-lo[i]-lo[k]-shift)
    bad=no_separation.min(axis=1)
    # When high-a / high-b points share a level with low-a points, the
    # secondary proof requires a_low+a_high >= 1. Separating the two sum
    # ranges is a sufficient way of enforcing this, with a vanishing gap.
    bad=np.append(bad,hi[1,5]-lo[2,5])
    return area,bad


def search(rounds,seed):
    rng=np.random.default_rng(seed)
    best=(evaluate(base)[0],base.copy())
    # A smooth penalty on violated separating inequalities allows probes on
    # both sides of an active face before seeking a feasible point.
    for r in range(rounds):
        start=base if r==0 else best[1]+rng.uniform(-.055,.055,8)
        for penalty in (5,100,10000):
            def objective(p):
                area,bad=evaluate(p)
                return -area+penalty*np.maximum(bad,0)@np.maximum(bad,0)
            res=minimize(objective,start,method="SLSQP",bounds=[
                (.45,.9),(1.,1.35),(1.,1.35),(1.26,1.52),(1.26,1.52),
                (-.7,.7),(-.7,.7),(-.7,.7)],options={"maxiter":130,"ftol":1e-12})
            start=res.x
        a,viol=evaluate(start)
        print(r,round(a,9),round(max(viol),9),np.round(start,7),flush=True)
        if a>best[0] and max(viol)<1e-6:
            best=(a,start)


if __name__ == "__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds",type=int,default=25)
    parser.add_argument("--seed",type=int,default=142)
    args=parser.parse_args()
    search(args.rounds,args.seed)
