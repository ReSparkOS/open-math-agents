"""Independent polygon-only, Euclidean, order-24 pair recount for board 0065."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from phase5_three_sites import BASE,FULL,certify,mask,minimal_core,peel,points
from torus_polygons import source_regions


def eligible(q=24):
    polys=source_regions(eps=F(1,10000))
    edges=[]
    from math import lcm
    D=lcm(q*77,2*q,*(v.denominator for p in polys for z in p for v in z))
    R=3*D//(2*q)
    for poly in polys:
        pp=[(int(x*D),int(y*D)) for x,y in poly]
        for (a,b),(c,d) in zip(pp,pp[1:]+pp[:1]):
            for i,j in product(range(-1,2),repeat=2):
                edges.append((a+i*D,b+j*D,c-a,d-b))
    for p in points(FULL^BASE):
        x=p[0]*(D//q)+D//(7*q)
        y=p[1]*(D//q)+2*(D//(11*q))
        for a,b,u,v in edges:
            w,t=x-a,y-b
            dot=w*u+t*v
            length=u*u+v*v
            if dot<=0: lhs,rhs=w*w+t*t,R*R
            elif dot>=length: lhs,rhs=(w-u)**2+(t-v)**2,R*R
            else: lhs,rhs=(w*v-t*u)**2,R*R*length
            if lhs<rhs: break
        else:
            yield p


def run():
    cand=list(eligible())
    donor={}
    for p in cand:
        s=BASE|mask([p])
        c=peel(s)[0]
        if not c: donor[p]=None
        else:
            good={d for d in points(minimal_core(c)&BASE) if not peel(s^mask([d]))[0]}
            if good:donor[p]=good
    nfree=sum(t is None for t in donor.values())
    print("q=24, physical polygon edges only, radius >=3/2 grid steps:",
          len(cand),"candidates,",nfree,"individually free,",len(donor)-nfree,"individually one-deletion")
    counts=Counter()
    lost=[]
    for p,r in combinations(donor,2):
        s=BASE|mask([p,r])
        d1,d2=donor[p],donor[r]
        if d1 is None and d2 is None:
            c=peel(s)[0]
            if not c:
                counts["already_jointly_free"]+=1
                continue
            opts=points(minimal_core(c)&BASE)
            tag="free_free_needs_deletion"
        elif d1 is None or d2 is None:
            opts=d2 if d1 is None else d1
            tag="free_and_cost_one"
        else:
            opts=d1&d2
            tag="two_cost_one"
        for d in sorted(opts):
            if not peel(s^mask([d]))[0]:
                counts[tag]+=1
                if tag=="free_free_needs_deletion":
                    lost.append((p,r,d,certify(s^mask([d]),False)[2]))
                break
    print("successful pairs by class",dict(sorted(counts.items())))
    print("before",sum(counts.values())-len(lost),"after",sum(counts.values()))
    for l in lost:print("recovered pair, one working donor, verified ordered midpoint rows",l)


if __name__=="__main__":
    run()
