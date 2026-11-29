"""Look for certified area gains by exchanging rational triangular cells.

The four equal-area triangles in each pixel have edges on the lines used by
the 7/24 construction. All conflict tests below use integer arithmetic.
"""
import argparse
import itertools
from functools import lru_cache


shapes = [((0,0),(1,0),(0,2)),((1,0),(2,0),(0,2)),
          ((0,2),(2,0),(1,2)),((1,2),(2,0),(2,2))]
normals = [(1,0),(0,1),(1,1),(2,1)]


def projections(vertices):
    return [(min(a*x+b*y for x,y in vertices),max(a*x+b*y for x,y in vertices))
            for a,b in normals]


local = [projections(p) for p in shapes]


@lru_cache(None)
def midpoint_offsets(t1,t2,px,py):
    out = []
    for dx,dy in itertools.product(range(px+1),range(py+1)):
        for t3 in range(4):
            for l,(a,b) in enumerate(normals):
                shift = 2*((px-2*dx)*a+(py-2*dy)*b)
                low1,hi1 = local[t1][l]
                low2,hi2 = local[t2][l]
                low3,hi3 = local[t3][l]
                if low1+low2+shift>=2*hi3 or hi1+hi2+shift<=2*low3:
                    break
            else:
                out.append((dx,dy,t3))
    return out


def a_profile(vertices,maximum=False):
    """Extremal first coordinate at each integer value of the coordinate sum."""
    left = min(a+b for a,b in vertices)
    right = max(a+b for a,b in vertices)
    result = {}
    for s in range(left,right+1):
        vals=[]
        for (a,b),(c,d) in zip(vertices,vertices[1:]+vertices[:1]):
            x,y=a+b,c+d
            if x==y:
                if s==x:
                    vals.extend([a,c])
            elif min(x,y)<=s<=max(x,y):
                num=(s-x)*(c-a)
                assert num%(y-x)==0
                vals.append(a+num//(y-x))
        result[s]=(max if maximum else min)(vals)
    return left,right,result


def model(m, flexible=False, center=None):
    assert m%2==0
    cells=list(itertools.product(range(m),range(m),range(4)))
    edges=set()
    base=set()
    profiles=[]
    for n,(i,j,t) in enumerate(cells):
        pts=[(2*i+a,2*j+b) for a,b in shapes[t]]
        lower=a_profile(pts)
        upper=a_profile(pts,True)
        profiles.append((lower[0],lower[1],lower[2],upper[2]))
        # Centroid test is exact for the published shape if 12 divides m.
        x=sum(a for a,b in pts)
        y=sum(b for a,b in pts)
        den=6*m
        s=x+y
        if ((2*x>=den and 3*s>=2*den and 6*s<=7*den)
                or (2*x>=den and 2*y<den and 6*s>=7*den and 12*s<=17*den)
                or (2*x<den and 2*y>=den and 6*s>=7*den and 12*s<=17*den
                    and 2*(2*x+y)>=3*den)):
            base.add(n)
    conditional=set()
    for n1,(x1,y1,t1) in enumerate(cells):
        for n2 in range(n1,len(cells)):
            x2,y2,t2=cells[n2]
            mixed_a=(x1<m//2)!=(x2<m//2)
            mixed_b=(y1<m//2)!=(y2<m//2)
            if mixed_a or (flexible and mixed_b):
                lo1,hi1,p1,q1=profiles[n1]
                lo2,hi2,p2,q2=profiles[n2]
                lo=max(lo1,lo2)
                hi=min(hi1,hi2)
                if not flexible and lo<hi and any(p1[s]+p2[s]<2*m for s in range(lo,hi+1)):
                    edges.add((n1,n2))
                if flexible:
                    for strip in range(lo,hi):
                        for s in (strip,strip+1):
                            low=p1[s]+p2[s]
                            high=q1[s]+q2[s]
                            for mode,bad in enumerate((mixed_a and low<2*m,mixed_a and high>2*m,
                                    mixed_b and 2*s-high<2*m,mixed_b and 2*s-low>2*m)):
                                if bad:
                                    conditional.add((n1,n2,strip,mode))
            sx,sy=x1+x2,y1+y2
            offsets=midpoint_offsets(t1,t2,sx%2,sy%2)
            shifts=[(0,m),(m,0),(m,m)]
            if center is not None:
                shifts += [(0,-m),(-m,0),(-m,-m)]
            for hx,hy in shifts:
                ix,iy=(sx+hx)//2,(sy+hy)//2
                for dx,dy,t3 in offsets:
                    i,j=ix+dx,iy+dy
                    if 0<=i<m and 0<=j<m:
                        n3=4*(m*i+j)+t3
                        if center is not None:
                            lo1,hi1=profiles[n1][:2]
                            lo2,hi2=profiles[n2][:2]
                            lo3,hi3=profiles[n3][:2]
                            h=2*(hx+hy)
                            delta=max(lo1-hi2,lo2-hi1,0)
                            twice_y=(min(2*hi3,hi1+hi2+h) if h>0 else
                                     max(2*lo3,lo1+lo2+h))
                            if delta*delta-2*h*(twice_y-4*m*center)+h*h>=0:
                                continue
                        edges.add(tuple(sorted({n1,n2,n3})))
    if m%12==0:
        assert 24*len(base)==7*len(cells)
        assert all(not base.issuperset(edge) for edge in edges)
    return cells,base,edges,conditional


def conflict_packing(conflicts):
    used=set()
    count=0
    for edge in sorted(conflicts,key=lambda e:(len(e),e)):
        if used.isdisjoint(edge):
            used.update(edge)
            count+=1
    return count


def section_caps(cells,m):
    """Weights are one-sided limits of horizontal slice lengths in (a,s)
    coordinates, including both real lifts of s mod 1. The slice cap is m
    because the full circle length is 2m in these integer units.
    """
    caps={}
    for n,(i,j,t) in enumerate(cells):
        poly=[(2*i+a,2*j+b) for a,b in shapes[t]]
        lo,hi,minimum=a_profile(poly)
        _,_,maximum=a_profile(poly,True)
        for strip in range(lo,hi):
            for side in (0,1):
                s=strip+side
                size=maximum[s]-minimum[s]
                if size:
                    weights=caps.setdefault((strip%(2*m),side),{})
                    weights[n]=weights.get(n,0)+size
    return [(m,v) for v in caps.values()]


def exchange(cells,base,edges,limit,seconds,conditional=(),caps=()):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    import threading
    outside=set(range(len(cells)))-base
    blockers={n:[] for n in outside}
    for e in edges:
        extra=set(e)-base
        if len(extra)==1:
            n=next(iter(extra))
            blockers[n].append(tuple(x for x in e if x!=n))
    live={n for n in outside if () not in blockers[n] and conflict_packing(blockers[n])<=limit}
    universe=base|live
    clauses=[[-(n+1) for n in edge] for edge in edges if universe.issuperset(edge)]
    editable={-lit-1 for row in clauses for lit in row} & base
    maxvar=len(cells)
    strips={}
    for a,b,s,mode in conditional:
        if a not in universe or b not in universe:
            continue
        state=strips.setdefault(s,tuple(len(cells)+4*s+t+1 for t in range(4)))
        clauses.append([-(a+1),-(b+1),-state[mode]])
        if a in base: editable.add(a)
        if b in base: editable.add(b)
    for state in strips.values():
        maxvar=max(maxvar,max(state))
        clauses.append(list(state))
    for bound,weights in caps:
        lits=[n+1 for n,w in weights.items() if n in universe for _ in range(w)]
        if len(lits)<=bound: continue
        editable.update(n for n in weights if n in base)
        cap=CardEnc.atmost(lits,bound=bound,top_id=maxvar,encoding=EncType.seqcounter)
        clauses.extend(cap.clauses)
        maxvar=max(maxvar,cap.nv)
    if len(live)<=limit or len(editable)<limit:
        return "infeasible",None,len(live)
    rm=CardEnc.equals([-(n+1) for n in sorted(editable)],bound=limit,
                      top_id=maxvar,encoding=EncType.seqcounter)
    add=CardEnc.atleast([n+1 for n in sorted(live)],bound=limit+1,
                        top_id=rm.nv,encoding=EncType.seqcounter)
    with Solver(name="glucose42",bootstrap_with=clauses+rm.clauses+add.clauses) as solver:
        timer=threading.Timer(seconds,solver.interrupt)
        timer.start()
        try:
            sat=solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if not sat:
            return ("infeasible" if sat is False else "timeout"),None,len(live)
        values=set(solver.get_model())
    chosen=(base-editable)|{n for n in editable|live if n+1 in values}
    assert len(chosen)>len(base) and all(not chosen.issuperset(e) for e in edges)
    modes={s:next(t for t in range(4) if state[t] in values) for s,state in strips.items()}
    assert not any(a in chosen and b in chosen and modes[s]==t for a,b,s,t in conditional)
    assert all(sum(w for n,w in weights.items() if n in chosen)<=bound for bound,weights in caps)
    print("strip modes",sorted(modes.items()),flush=True)
    return "gain",chosen,len(live)


def global_test(cells,edges,conditional,caps,target,seconds):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    import threading
    clauses=[[-(i+1) for i in e] for e in edges]
    states={}
    for a,b,s,t in conditional:
        state=states.setdefault(s,tuple(len(cells)+4*s+j+1 for j in range(4)))
        clauses.append([-(a+1),-(b+1),-state[t]])
    top=len(cells)
    for state in states.values():
        clauses.append(list(state))
        top=max(top,max(state))
    for bound,weights in caps:
        lits=[n+1 for n,w in weights.items() for _ in range(w)]
        if len(lits)>bound:
            cap=CardEnc.atmost(lits,bound=bound,top_id=top,encoding=EncType.seqcounter)
            clauses.extend(cap.clauses)
            top=cap.nv
    least=CardEnc.atleast(list(range(1,1+len(cells))),bound=target,top_id=top,encoding=EncType.totalizer)
    with Solver(name="glucose42",bootstrap_with=clauses+least.clauses) as solver:
        timer=threading.Timer(seconds,solver.interrupt)
        timer.start()
        try:
            sat=solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if sat is not True:
            return ("infeasible" if sat is False else "timeout"),None,None
        values=set(solver.get_model())
    chosen={n for n in range(len(cells)) if n+1 in values}
    modes={s:next(t for t in range(4) if state[t] in values) for s,state in states.items()}
    assert len(chosen)>=target and all(not chosen.issuperset(e) for e in edges)
    assert all(a not in chosen or b not in chosen or modes[s]!=t for a,b,s,t in conditional)
    assert all(sum(w for n,w in weights.items() if n in chosen)<=bound for bound,weights in caps)
    return "feasible",sorted(chosen),modes


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mesh",type=int,default=12)
    p.add_argument("--budget",type=int,default=8)
    p.add_argument("--seconds",type=int,default=60)
    p.add_argument("--flexible",action="store_true")
    p.add_argument("--section-only",action="store_true",
                   help="Use the necessary half-circle bound in place of a secondary height proof")
    from fractions import Fraction
    p.add_argument("--center",type=Fraction,help="Use the squared distance from this sum level as primary height")
    p.add_argument("--global-target",type=int,help="Search the whole mesh for this many cells")
    args=p.parse_args()
    cells,base,edges,conditional=model(args.mesh,args.flexible or args.section_only,args.center)
    caps=section_caps(cells,args.mesh) if args.section_only else []
    if args.section_only: conditional=()
    print("cells",len(cells),"baseline",len(base),"forbidden pairs/triples",len(edges),
          "conditional pairs",len(conditional),flush=True)
    if args.global_target is not None:
        print(global_test(cells,edges,conditional,caps,args.global_target,args.seconds),flush=True)
        raise SystemExit
    for r in range(1,args.budget+1):
        status,chosen,live=exchange(cells,base,edges,r,args.seconds,conditional,caps)
        print(r,status,"eligible new cells",live,flush=True)
        if chosen:
            print("remove",[cells[n] for n in sorted(base-chosen)],flush=True)
            print("add",[cells[n] for n in sorted(chosen-base)],flush=True)
            break
