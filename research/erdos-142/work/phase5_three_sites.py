"""Exact board-0055 three-site deletion test. Standard library only.

Use --global for all cardinality-minimal deletions, anywhere in the baseline.
Use --proofs to print integer heights on the positive witnesses and one
finite obstruction for each necessary edge site in the restricted test.

Continuum consequence for any 0 < e < 1/24: set
U = {(u,v) in (0,1)^2 : 24e < u+v < 1} and p_U = (p+U)/24.
Every one of the 35 distinct old patches lies in the published T(e).
A, B, C = ADDED. Each of the four cores contains one added site (C,B,A,A).
Translate each core by the same (u,v)/24. Whenever its new point lies in
an admissible S, one of its old sites is absent from S. The old patches
are all disjoint, so after integration the missing old area is at least
2|S intersect A_U| + |S intersect B_U| + |S intersect C_U|.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations,product

Q=24
ADDED=((7,11),(8,11),(9,10))
REMOVED=((10,23),(11,22),(22,11),(23,10),(15,1))
# Each vertex in each set is a midpoint of distinct vertices in the same set.
# Only the new sites may recur. The four disjoint sets of old sites force
# four separate deletions without any optimization or search.
OBSTRUCTIONS=(
    ((7,22),(9,10),(11,22),(13,10),(17,10),(21,10)),
    ((8,11),(12,11),(16,11),(18,11),(20,11),(22,11)),
    ((7,11),(9,21),(10,20),(12,8),(13,7),(14,3),(14,6),(15,5),(15,9),
     (15,12),(16,7),(17,5),(18,10),(19,7),(19,10),(20,4),(21,8),
     (23,8),(23,9),(23,10)),
    ((7,11),(8,23),(10,23),(13,11),(17,11),(19,11),(21,11)),
)
# A shorter certificate has each obstruction on one cyclic line. For C, B,
# A, A the directions are (1,6), (1,0), (1,12), (8,1), respectively.
LINE_OBSTRUCTIONS=(
    OBSTRUCTIONS[0],
    ((8,11),(12,11),(14,11),(16,11),(18,11),(22,11)),
    OBSTRUCTIONS[3],
    ((7,11),(7,23),(15,3),(15,9),(15,12),(23,1),(23,7),(23,10)),
)


def mask(points):
    return sum(1<<(Q*x+y) for x,y in points)


def points(s):
    while s:
        a=s&-s
        yield divmod(a.bit_length()-1,Q)
        s-=a


def published(i,j):
    a,b=(i+F(1,7))/24,(j+F(2,11))/24
    s=a+b
    e=F(1,10000)
    if a>F(1,2) and F(2,3)<s<F(7,6):
        return True
    if F(7,6)+e<s<F(17,12):
        return (a>F(1,2)>b or (a<F(1,2)<b and a+s>F(3,2)+e))
    return False


BASE=mask((i,j) for i,j in product(range(Q),repeat=2) if published(i,j))
FULL=(1<<(Q*Q))-1
CENTERS=list(product(range(12),repeat=2))
FIBRES=[mask((x+i,y+j) for i,j in product((0,12),repeat=2)) for x,y in CENTERS]
NEG_FIBRES=[mask(((-x-i)%Q,(-y-j)%Q) for i,j in product((0,12),repeat=2))
            for x,y in CENTERS]
LEFT=[sum(((1<<(Q-j))-1)<<(Q*i) for i in range(Q)) for j in range(Q)]
ROWS=[(2*x*Q,2*y,LEFT[2*y]) for x,y in CENTERS]


def peel(s,record=False):
    neg=mask(((-x)%Q,(-y)%Q) for x,y in points(s))
    active=[i for i,f in enumerate(FIBRES) if s&f]
    layers=[]
    while active:
        surviving=[]
        deleted=[]
        for c in active:
            dx,dy,lo=ROWS[c]
            r=((neg<<dx)&FULL)|(neg>>(Q*Q-dx))
            r=((r&lo)<<dy)|((r&~lo)>>(Q-dy))
            if s&r&~FIBRES[c]:
                surviving.append(c)
            else:
                deleted.append(c)
        if not deleted:break
        if record:layers.append(deleted)
        for c in deleted:
            s &= ~FIBRES[c]
            neg &= ~NEG_FIBRES[c]
        active=surviving
    return s,layers


def minimal_core(residual):
    # Every retained vertex is necessary in this particular obstruction.
    for x,y in list(points(residual)):
        b=1<<(Q*x+y)
        if residual&b:
            smaller,_=peel(residual^b)
            if smaller:residual=smaller
    return residual


def exact_deletions(add,max_cost):
    """Every solution must hit a computed obstruction at one of its old sites."""
    whole=BASE|add
    for budget in range(max_cost+1):
        winners=set()
        seen=set()
        def branch(drop):
            if drop in seen:return
            seen.add(drop)
            core,_=peel(whole^drop)
            if not core:
                winners.add(drop)
                return
            if drop.bit_count()==budget:return
            branch_points=minimal_core(core)&BASE
            for x,y in points(branch_points):
                branch(drop|(1<<(Q*x+y)))
        branch(0)
        if winners:return sorted(winners)
    raise ValueError('No solution within supplied bound')


def certify(s,verbose):
    residual,layers=peel(s,True)
    assert not residual
    by_class={CENTERS[c]:3**(len(layers)-1-i) for i,L in enumerate(layers) for c in L}
    h={(x,y):by_class[x%12,y%12] for x,y in points(s)}
    checked=0
    for m in h:
        for x in h:
            z=((2*m[0]-x[0])%Q,(2*m[1]-x[1])%Q)
            if z in h:
                assert h[x]+h[z]-2*h[m]>=int(x!=z)
                checked+=1
    if verbose:print('integer heights by quotient point',sorted(by_class.items()))
    return len(layers),max(h.values()),checked


def check_core(s):
    pair={}
    for m in points(s):
        for x in points(s):
            z=((2*m[0]-x[0])%Q,(2*m[1]-x[1])%Q)
            if x!=z and s&mask([z]):
                pair[m]=(x,z)
                break
        assert m in pair
    return pair


def continuum_check(obstructions):
    old=[p for core in obstructions for p in core if p not in ADDED]
    assert len(old)==len(set(old))
    assert [[p for p in core if p in ADDED] for core in obstructions]==[
        [ADDED[2]],[ADDED[1]],[ADDED[0]],[ADDED[0]]]
    # If 24e < u+v < 1, coordinates of (i+u,j+v) remain in the same
    # quadrant and i+j < i+j+u+v < i+j+1. Also 2u+v > 24e.
    # The integer conditions below place the entire patch in one polygon.
    for i,j in old:
        low=(i>=12 and 16<=i+j<=27)
        high=(28<=i+j<=33 and (i>=12>j or (i<12<=j and 2*i+j>=36)))
        assert low or high
    # For open cells, the upper trim excludes (17,11) when u+v <= 24e.
    # At u+v > 1, (22,11) lies above the published upper cutoff.
    assert (17,11) in old and (22,11) in old
    e=F(1,10000)
    patch_area=(1-(24*e)**2)/(2*24**2)
    assert patch_area==F(1562491,1800000000)
    print('disjoint old patches',len(old),'area per patch at e=1/10000:',patch_area)


def main(glob,verbose):
    assert BASE.bit_count()==166 and not BASE&mask(ADDED) and mask(REMOVED)&BASE==mask(REMOVED)
    certify(BASE,False)
    for obstructions in (OBSTRUCTIONS,LINE_OBSTRUCTIONS):
        continuum_check(obstructions)
        used=0
        for witnesses in obstructions:
            core=mask(witnesses)
            assert core&~(BASE|mask(ADDED))==0 and core&BASE and not (core&BASE&used)
            triple=check_core(core)
            assert len(triple)==len(witnesses)
            used|=core&BASE
            if verbose:print('disjoint old-site obstruction',triple)
    for core,p,d in zip(LINE_OBSTRUCTIONS,(ADDED[2],ADDED[1],ADDED[0],ADDED[0]),
                        ((1,6),(1,0),(1,12),(8,1))):
        assert set(core)<={((p[0]+k*d[0])%Q,(p[1]+k*d[1])%Q) for k in range(Q)}
    for n in (1,2,3):
        for selection in combinations(ADDED,n):
            s=BASE|mask(selection)
            choices=[mask(r) for k in range(6) for r in combinations(REMOVED,k)
                     if not peel(s^mask(r))[0]]
            minimal=[v for v in choices if not any(u!=v and u&v==u for u in choices)]
            assert len(minimal)==1
            d=minimal[0]
            height=certify(s^d,verbose)
            print('added',selection,'restricted minima',list(points(d)),'height layers, cap, ordered triples',height)
            for p in points(d):
                remaining=s^mask(REMOVED)^mask([p])
                proof=check_core(minimal_core(peel(remaining)[0]))
                assert proof
                if verbose:print('retaining',p,'forbidden triples by middle',proof)
            if glob:
                best=exact_deletions(mask(selection),d.bit_count())
                assert all(not (u&~BASE) for u in best)
                print('unrestricted cost',best[0].bit_count(),'choices',len(best),
                      'all minimizers',[list(points(u)) for u in best],flush=True)
                for u in best:certify(s^u,verbose)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--global',dest='glob',action='store_true')
    ap.add_argument('--proofs',action='store_true')
    args=ap.parse_args()
    main(args.glob,args.proofs)
