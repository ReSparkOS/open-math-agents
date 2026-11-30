"""Exact integer checks for quadratic compression and the exponential example."""
from fractions import Fraction
from itertools import combinations, product


def rows(points):
    return [(x,y,z) for x,z in combinations(points,2) for y in points if x+z-2*y==1]


def trial(points, prime, denominator):
    targets=rows(points)
    probabilities=[Fraction() for _ in targets]
    largest_offsets=0
    for t in range(denominator):
        images={x: prime*((t*x)%denominator)//denominator for x in points}
        bad=set()
        for x,y,z in product(points, repeat=3):
            if x==y==z:
                continue
            if (images[x]+images[z]-2*images[y])%prime==0:
                bad.update((x,y,z))
        survivors=[(i,(x,y,z)) for i,(x,y,z) in enumerate(targets)
                   if not bad.intersection((x,y,z))]
        offsets={(images[x]+images[z]-2*images[y])%prime for _,(x,y,z) in survivors}
        assert 0 not in offsets and len(offsets)<=4
        largest_offsets=max(largest_offsets,len(offsets))
        for i,row in survivors:
            x,y,z=row
            off=(images[x]+images[z]-2*images[y])%prime
            inverse=pow(off,-1,prime)
            labels=sorted(set(row))
            low={j:images[j]*inverse%prime for j in labels}
            good=0
            for bits in product((0,1),repeat=len(labels)):
                high={j:low[j]+b*prime for j,b in zip(labels,bits)}
                good+=high[x]+high[z]-2*high[y]==1
            assert 4*good>=2**len(labels)
            probabilities[i]+=Fraction(good,len(offsets)*2**len(labels))
    minimum=min(probabilities)/denominator
    print(f"p={prime}, phases={denominator}, rows={len(targets)}, max offsets={largest_offsets}, minimum success={minimum}")
    return minimum


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**j*int(c)*determinant([r[:j]+r[j+1:] for r in matrix[1:]])
               for j,c in enumerate(matrix[0]) if c)


def minors():
    # Incidence rows are anchored at position zero.
    for dim in (1,2,3):
        def row(i,j,k):
            return tuple(int(i==h)+int(k==h)-2*int(j==h) for h in range(1,dim+1))
        possible=sorted({row(i,j,k) for i,j,k in product(range(dim+1),repeat=3)})
        actual=max(abs(determinant(m)) for m in combinations(possible,dim))
        assert actual==2**dim
        print(f"anchored dimension={dim}, largest absolute full minor={actual}")


if __name__=="__main__":
    cap=(0,4,6,7,9,13,15)
    for p in (31,3533):
        floor=trial(cap,p,257)
        if p>=72*len(cap)**2:
            assert floor>=Fraction(1,32)
    minors()
    for m in range(2,19):
        points=[2**j-1 for j in range(m)]
        assert not any((x+z)%2==0 and (x+z)//2 in points for x,z in combinations(points,2))
        assert all(points[0]+points[i+1]-2*points[i]==1 for i in range(m-1))
    print("all forced dyadic chains through 18 points checked")

