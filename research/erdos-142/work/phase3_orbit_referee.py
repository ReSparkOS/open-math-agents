"""Independent referee for the all-phase single-window area calculation.

Integrate the indicator of each grid sample by a vertical trapezoid sweep.
On each sample, construct reflection triples in ordinary coordinates. Verify
each reported maximizing mask and rule out all masks of larger cardinality.
Only the Python standard library is required.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import json,sys
from pathlib import Path


def sample(q,h,x,y):
    n=q//2
    result=set()
    for i,j in product(range(q),repeat=2):
        a,b=(i+x)/q,(j+y)/q
        if i>=n and F(2,3)<a+b<=F(7,6):
            result.add((i,j))
        if (i>=n) != (j>=n) and F(7,6)+h<a+b<=F(17,12):
            if i>=n or 2*a+b>F(3,2)+h:
                result.add((i,j))
    return frozenset(result)


def vertical_sweep(q,h):
    # List every non-axis boundary that a translated grid sample can cross,
    # deriving intercepts from the four thresholds in the polygon definition.
    lines={(F(0),F(0)),(F(0),F(1))}
    for i,j in product(range(q),repeat=2):
        for a,b in ((1,F(2,3)),(1,F(7,6)),(1,F(7,6)+h),(1,F(17,12)),(2,F(3,2)+h)):
            slope=-a
            intercept=q*b-a*i-j
            if intercept>0 and intercept+slope<1: lines.add((slope,intercept))
    xs={F(0),F(1)}
    for (m,b),(t,c) in combinations(lines,2):
        if t!=m:
            x=(b-c)/(t-m)
            if 0<x<1: xs.add(x)
    xs=sorted(xs)
    ans=defaultdict(F)
    for left,right in zip(xs,xs[1:]):
        xm=(left+right)/2
        bands=sorted((m*xm+b,m,b) for m,b in lines if 0<=m*xm+b<=1)
        for (v,_,_),(w,_,_) in zip(bands,bands[1:]):
            if w>v:
                ans[sample(q,h,xm,(v+w)/2)]+=(right-left)*(w-v)
    assert sum(ans.values())==1
    return ans


class Direct:
    def __init__(self,q,universe):
        self.q=q
        groups=defaultdict(set)
        for x,y in universe: groups[(2*x%q,2*y%q)].add((x,y))
        self.groups=groups
        self.rows=defaultdict(list)
        for a,b in combinations(universe,2):
            c=((a[0]+b[0])%q,(a[1]+b[1])%q)
            if c in groups: self.rows[c].append((a,b))

    def feasible(self,S):
        present=frozenset(c for c,points in self.groups.items() if points&S)
        while present:
            blocked=frozenset(c for c in present if any(x in S and y in S for x,y in self.rows[c]))
            if blocked==present: return False
            for c in present-blocked: S-=self.groups[c]
            present=blocked
        return True


def verify(d):
    q=d["q"]; n=q//2; h=F(d["epsilon"])
    weights=vertical_sweep(q,h)
    records=defaultdict(F); phases=[]
    for ch in d["chambers"]:
        s=sample(q,h,*map(F,ch["phase"]))
        records[s]+=F(ch["weight"])
        phases.append(s)
    assert records==weights
    baseline=sum(area*len(s) for s,area in weights.items())/q**2
    assert baseline==F(d["template_area"])
    seen=set(); above=0; rigid=0
    for cell in d["cells"]:
        x,y=cell["base_cell"]
        assert 0<=x<n and 0<=y<n and (x,y) not in seen
        seen.add((x,y))
        tags=[(x+i*n,y+j*n) for i,j in product((0,1),repeat=2)]
        tagset=set(tags)
        delta=F(0)
        for S,(old,good),ch in zip(phases,cell["best"],d["chambers"],strict=True):
            assert len(S&tagset)==old
            opt=good[0].bit_count()
            outside=set(S)-tagset
            g=Direct(q,outside|tagset)
            found=[]
            for m in range(16):
                if m.bit_count()<opt: continue
                use=outside|{t for j,t in enumerate(tags) if m>>j&1}
                if g.feasible(use):
                    assert m.bit_count()==opt
                    found.append(m)
            assert set(found)==set(good)
            delta+=F(ch["weight"])*(opt-old)
        assert delta==F(cell["mean_extra_lifts"])
        rigid+=delta==0
        above+=baseline+delta/q**2<=F(7,24)
    assert len(seen)==n**2
    print("PASS",q,"epsilon",h,"template area",baseline,"rigid windows",rigid,
          "record excluded",above,"of",len(seen))


def verify_family(d):
    q=12;n=6
    def value(coeff,t): return sum(F(a)*t**k for k,a in enumerate(coeff))
    def largest(poly):
        a,b,c=map(F,poly)
        mid=[-b/(2*c)] if c<0 and 0 < -b/(2*c) < 1 else []
        return max(value(poly,t) for t in [F(0),F(1)]+mid)
    # Independent sign-change check for vertex positions. For each pair of
    # nonparallel arrangement lines find its planar intersection at delta=0,1.
    # All line relations at that vertex are affine throughout the interval.
    lines=[(1,0,F(0),F(k)) for k in (0,1)]+[(0,1,F(0),F(k)) for k in (0,1)]
    lines += [(1,1,F(0),F(1))]+[(1,1,F(1),F(k)) for k in (0,1)]
    lines += [(2,1,F(1),F(k)) for k in (0,1,2)]
    for (a,b,r,k),(A,B,R,K) in combinations(lines,2):
        det=a*B-b*A
        if not det:
            if (a,b)==(A,B): assert (k-K)*(k+r-K-R)>=0
            continue
        for P,Q,s,j in lines:
            def side(t):
                y=((K+R*t)*a-(k+r*t)*A)/det
                x=((k+r*t)*B-(K+R*t)*b)/det
                return P*x+Q*y-s*t-j
            assert side(0)*side(1)>=0
    assert len(d["windows"])==36
    for t in (F(1,5),F(2,5),F(4,5)):
        weights=vertical_sweep(q,t/q)
        baseline=sum(w*len(s) for s,w in weights.items())/q**2
        assert baseline==value(d["baseline"],t)
        for r in d["windows"]:
            x,y=r["base_cell"]
            tags=[(x+i*n,y+j*n) for i,j in product((0,1),repeat=2)]
            M=F(0)
            for s,w in weights.items():
                outside=set(s)-set(tags)
                g=Direct(q,outside|set(tags))
                for k in range(4,-1,-1):
                    if any(g.feasible(outside|set(opt)) for opt in combinations(tags,k)):
                        M+=w*(k+len(outside))/q**2
                        break
                else: raise AssertionError("no feasible completion")
            assert M==value(r["upper"],t) and M-baseline==value(r["gain"],t)
    assert value(d["baseline"],F(1))+F(4,q*q)==F(d["large_eps_ceiling"])<F(7,24)
    for r in d["windows"]:
        assert (largest(r["upper"])<=F(7,24))==r["all_eps_impossible"]
        assert all(F(c)==0 for c in r["gain"])==r["unchanged_small_eps"]
    print("PASS. All 36 quadratic bounds for 0<12*epsilon<1, three independent evaluation points,",
          "all phase-line intersection signs constant. Larger-epsilon ceiling:",d["large_eps_ceiling"])


if __name__=="__main__":
    if sys.argv[1]=="--family": verify_family(json.loads(Path(sys.argv[2]).read_text()))
    else:
        for name in sys.argv[1:]:
            verify(json.loads(Path(name).read_text()))
