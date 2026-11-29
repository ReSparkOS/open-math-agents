"""Exhaust all subsets of (Z/q)^2 for q=2,3,4 and test slice-max projection.

All row checks use coordinates and integer heights. Endpoint levels with
strict majority always supply every middle site; exact halves need not.
"""
from collections import Counter
from itertools import combinations_with_replacement,product


def inspect(q):
    xy=list(product(range(q),repeat=2))
    n=len(xy)
    diag=[(x+y)%q for x,y in xy]
    pair_rows=[[] for _ in xy]
    nontrivial=[[] for _ in xy]
    for mid,(mx,my) in enumerate(xy):
        for left,(lx,ly) in enumerate(xy):
            right=((2*mx-lx)%q)*q+(2*my-ly)%q
            if left<=right:
                mask=(1<<left)|(1<<right)
                pair_rows[mid].append((left,right,mask))
                if left<right:
                    nontrivial[mid].append(mask)
    masks={}
    for k,(x,y) in enumerate(xy):
        c=(2*x%q,2*y%q)
        masks[c]=masks.get(c,0)|(1<<k)
    groups=list(masks.values())
    fibres=[sum(1<<k for k,d in enumerate(diag) if d==c) for c in range(q)]
    stats=Counter()
    equality_counterexample=None
    witness=None
    for original in range(1<<n):
        levels=[original&f for f in fibres]
        sample=original
        layers=[]
        while sample:
            free=0
            for group in groups:
                present=sample&group
                if present:
                    mid=(present&-present).bit_length()-1
                    if not any(mask&sample==mask for mask in nontrivial[mid]):
                        free|=present
            if not free:
                break
            layers.append(free)
            sample^=free
        if sample:
            continue
        stats['admissible']+=1
        heights={j:q*q*3**(len(layers)-i-1) for i,layer in enumerate(layers)
                 for j in range(n) if layer>>j&1}
        H=[max((heights[k] for k in heights if mask>>k&1),default=None) for mask in levels]
        for mid in heights:
            for x,z,bits in pair_rows[mid]:
                if bits&original!=bits:
                    continue
                delta=heights[x]+heights[z]-2*heights[mid]
                if x!=z:
                    dx=abs(xy[x][0]-xy[z][0]);dy=abs(xy[x][1]-xy[z][1])
                    assert delta>=min(dx,q-dx)**2+min(dy,q-dy)**2
                else:
                    assert delta>=0
        for i,j in combinations_with_replacement(range(q),2):
            small=min(levels[i].bit_count(),levels[j].bit_count())
            if 2*small<q:
                continue
            for k in range(q):
                if (i+j-2*k)%q or H[k] is None:
                    continue
                if 2*small==q:
                    if equality_counterexample is None:
                        distance=min(j-i,q+i-j)
                        if 2*(H[i]+H[j]-2*H[k])<distance**2:
                            equality_counterexample=(original,(i,j,k),H,list(heights.items()))
                    continue
                stats['majority_rows']+=1
                if i!=j:
                    stats['distinct_levels']+=1
                if i==j and i!=k:
                    stats['same_endpoints_other_double']+=1
                if i!=j and (2*i-2*j)%q==0:
                    stats['distinct_levels_equal_doubles']+=1
                    if witness is None:
                        witness=(original,(i,j,k),H)
                for mid in heights:
                    if diag[mid]!=k:
                        continue
                    stats['covered_middle_sites']+=1
                    assert any(bits&original==bits and sorted((diag[x],diag[z]))==[i,j]
                               for x,z,bits in pair_rows[mid])
                distance=min(j-i,q+i-j)
                assert 2*(H[i]+H[j]-2*H[k])>=distance**2
    print('q',q,'subsets',1<<n,dict(sorted(stats.items())))
    if witness:
        print('distinct endpoints of equal doubles example:',witness)
    if equality_counterexample:
        print('exactly-half extension counterexample:',equality_counterexample)


if __name__=='__main__':
    for q in (2,3,4):
        inspect(q)
