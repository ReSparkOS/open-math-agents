"""Exact checks for signed-difference profiles of integer sets without three-term progressions."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def cap(points):
    return all(x == y or 2*y-x not in points for x in points for y in points)


def profile(points, shifts):
    n, s = len(points), len(shifts)
    fibres = Counter(x - sum(d for d in shifts if x-d in points) for x in points)
    width = 1 << s
    eps = F(sum(k*(width-k) for k in fibres.values()), n*width)
    diffs = Counter(x-y for x in points for y in points)
    defect = F(sum(n-2*diffs[d] for d in shifts),n)
    assert eps<=F(2*s-1,2)*defect
    worst = F(0)
    for j in range(s+1):
        for J in combinations(shifts,j):
            counts = [diffs[sum(t*d for t,d in zip(sign,J))]
                      for sign in product((-1,1),repeat=j)]
            width_j = 1<<j
            error = F(sum(abs(width_j*c-n) for c in counts),n*width_j**2)
            assert error<=3*eps
            worst = max(worst,error)
    words = Counter(sum(a*d for a,d in zip(q,shifts)) for q in product((0,1),repeat=s))
    smooth = Counter()
    for x in points:
        for z,m in words.items():
            smooth[x+z]+=m
    energy = F(sum(m*m for m in smooth.values()),n*width**2)
    assert abs(energy-F(3,4)**s)<=3*eps
    assert F(n,len(smooth))<=energy
    return eps,worst,energy


def main():
    universe=range(1,13)
    count=0
    largest=F(0)
    for mask in range(1<<len(universe)):
        points={0}|{d for idx,d in enumerate(universe) if mask>>idx&1}
        if not cap(points):
            continue
        steps=[d for d in universe if any(x+d in points for x in points)]
        for s in range(1,4):
            for shifts in combinations(steps,s):
                eps,error,_=profile(points,shifts)
                if eps:
                    largest=max(largest,error/eps)
                count+=1
    print('Exhaustive interval [0,13), minimum 0:',count,'families; maximum mean-error/fibre-deficit ratio:',largest)
    for s in (3,5,8):
        ds=tuple(3**i for i in range(s))
        full={sum(d for d,b in zip(ds,row) if b) for row in product((0,1),repeat=s)}
        eps,err,e=profile(full,ds)
        assert eps==err==0 and e==F(3,4)**s
        reduced=full-{max(full)}
        eps,err,e=profile(reduced,ds)
        assert eps==F(1,1<<s)
        print('Ternary cube dimension',s,'one corner removed; fibre deficit',eps,'max signed error',err,'smoothed energy',e)
    for s in range(1,7):
        # The dual law puts mass 3/4 at 0 and 1/4 at pi in each coordinate.
        # The Fejer kernel evaluates to 0 off zero and 1 at zero.
        weights={chi:F(3,4)**(s-sum(chi))*F(1,4)**sum(chi)
                 for chi in product((0,1),repeat=s)}
        for support in product((0,1),repeat=s):
            moment=sum(w*(-1)**sum(i*j for i,j in zip(chi,support)) for chi,w in weights.items())
            assert moment == F(1,2)**sum(support)
    print('Exact moment dual identities for all parity tests through dimension 6.')

if __name__ == '__main__':
    main()

