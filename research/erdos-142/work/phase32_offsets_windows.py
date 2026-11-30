"""Exact finite checks for the parity and curvature bounds on pooled orbit windows."""
from fractions import Fraction as Q
from itertools import combinations, product


def free(sites):
    members=set(sites)
    return all((i+j)%2 or (i+j)//2 not in members for i,j in combinations(sites,2))


def sharp_boxes():
    for d in range(1,8):
        den=[3**j for j in range(1,d+1)]
        size=2*3**d
        hits=[n for n in range(size) if all(3*(n%q)<2*q for q in den)]
        masks={(n%2,*(n//q%2 for q in den)) for n in hits}
        assert len(masks)==len(hits)==2**(d+1) and free(hits)
    print('sharp convex-box examples in dimensions 1..7, largest count',len(hits))


def orbit_grid():
    total_pairs=tests=safe=mixed=deep_points=0
    for q in (7,11,13,17,19,29):
        for direction in ((1,3),(-2,1),(5,-3),(-1,-1),(1,0),(1,1)):
            for offset in ((0,0),(q//2,1),(2,-3)):
                count=2*q-2
                width=max(3,q//3)
                # height in units q^(-2) is twice the ordinary squared norm.
                # Hessian norm 4; diameter squared < 2*width^2 in these units.
                delta=width**2
                parity=[]; heights={}; cells={}; residues={}
                for n in range(count):
                    raw=tuple(a+n*b for a,b in zip(offset,direction))
                    pos=tuple(t%q for t in raw)
                    parity.append((n%2,*(t//q%2 for t in raw)))
                    # A convex half-square physical tile rather than the whole cube.
                    if max(pos)*2<q:
                        heights[n]=2*sum(t*t for t in pos)
                        cells[n]=tuple(t//width for t in pos)
                        residues[n]=pos
                for i,j in combinations(heights,2):
                    if parity[i]!=parity[j] or cells[i]!=cells[j]:continue
                    y=(i+j)//2
                    assert y in heights
                    assert tuple(2*t for t in residues[y])==tuple(s+t for s,t in zip(residues[i],residues[j]))
                    assert min(heights[i],heights[j])-delta<=heights[y]<=max(heights[i],heights[j])
                    total_pairs+=1
                levels=sorted(set(heights.values()))
                intervals=[(a,b+1) for a in levels for b in levels if a<=b]
                for band in intervals:
                    # Include pairs of separated bands, with varied lengths.
                    families=[(band,)]+[(band,u) for u in intervals[::5] if u[0]>band[1]]
                    for windows in families:
                        points=[n for n,h in heights.items() if any(a<=h<b for a,b in windows)]
                        tests+=1
                        if not free(points):continue
                        safe+=1
                        if len(windows)>1 and all(any(a<=heights[n]<b for n in points) for a,b in windows):
                            mixed+=1
                        seen=set()
                        for n in points:
                            for k,(a,b) in enumerate(windows):
                                if a+delta<=heights[n]<b:
                                    key=(k,parity[n],cells[n])
                                    assert key not in seen
                                    seen.add(key)
                                    deep_points+=1
    assert total_pairs>0 and mixed>0 and deep_points>0
    print('same-parity same-box pairs checked',total_pairs)
    print('window families',tests,'progression-free',safe,'using both separated bands',mixed,'deep sites',deep_points)


def max_bins(x,j):
    """Maximum sum over a union of at most j disjoint consecutive intervals."""
    outside=[0]*(j+1)
    inside=[None]*(j+1)
    for value in x:
        new_out=[max(v,w) if w is not None else v for v,w in zip(outside,inside)]
        new_in=[None]+[max(outside[k-1],inside[k] if inside[k] is not None else outside[k-1])+value
                       for k in range(1,j+1)]
        outside,inside=new_out,new_in
    return max(outside+[v for v in inside if v is not None])


def histogram_check():
    settings=0
    for p,n in ((11,10),(17,13),(23,18)):
        tile=[x for x in range(p) if x%4!=1]
        rank={x:i for i,x in enumerate(tile)}
        occupancy=Q(len(tile),p)
        scores=[(x*x+3*x)%p for x in tile]
        levels=sorted(set(scores))
        masses=[scores.count(v) for v in levels]
        for j in (1,2,3):
            square=Q(0)
            moments=[0]*len(levels)
            for a,b in product(range(p),repeat=2):
                counts=[0]*len(levels)
                for i in range(n):
                    site=(a+i*b)%p
                    if site in rank:counts[levels.index(scores[rank[site]])]+=1
                differences=[p*x-n*y for x,y in zip(counts,masses)]
                moments=[m+v*v for m,v in zip(moments,differences)]
                excess=max_bins(differences,j)
                square+=excess**2
            # p^2 samples, and discrepancies measured with denominator p.
            square/=p**4
            assert moments==[p*p*n*z*(p-z) for z in masses]
            h=(n-1).bit_length()
            # (a+b)^2 ≤ 2(a^2+b^2) keeps the verification rational.
            bound=2*((h+1)**2*2*j*n*occupancy+(2*j*occupancy)**2)
            assert square<=bound and square>0
            settings+=1
    print('exact postselected histogram second moments checked',settings)


if __name__=='__main__':
    sharp_boxes()
    orbit_grid()
    histogram_check()
