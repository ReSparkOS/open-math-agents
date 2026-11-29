"""Exact fifth-moment counterexample for the signed Fourier extension.

No third-party packages. The finite-field plane of two summation indices is
partitioned by its collision and progression lines. A Fourier character sums
to zero unless its weighted sum of sites vanishes. This counts that event via
point/line intersections even when the field has more than 10^20 sites.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import isqrt, prod

ZERO = (0, 0, 0)
J = (1, 0, 0)
K = (0, 1, 0)
CO = {-2: -1, -1: 2, 0: 2, 1: 2, 2: -1}
FEATURES = [(1,1,Fraction(1,2)), (2,1,1), (2,-1,1)]


def prime(p):
    # Lucas--Lehmer permits the large explicitly tested Mersenne prime.
    n = p.bit_length()
    if n > 5 and p == 2**n - 1:
        if any(n%i == 0 for i in range(2,isqrt(n)+1)):
            return False
        s = 4
        for _ in range(n-2):
            s = (s*s-2)%p
        return s == 0
    return p >= 2 and all(p%i for i in range(2,isqrt(p)+1))


def integer_mix(forms, weights):
    return tuple(sum(c*x for c,x in zip(weights,column)) for column in zip(*forms))


@cache
def waves(forms):
    terms = defaultdict(int)
    for freq in product(CO,repeat=len(forms)):
        if sum(freq) == 0:
            terms[integer_mix(forms,freq)] += prod(CO[f] for f in freq)
    return [(a,b,c,w) for (a,b,c),w in terms.items() if w]


def five_site_obstruction():
    """No modular aliasing when p>2 sum(sites)=48."""
    sites = (0,1,3,8,12)
    assert all(x+z != 2*y for x,y,z in combinations(sites,3))
    terms = defaultdict(int)
    for h in product(CO,repeat=5):
        if sum(h)==0 and sum(x*t for x,t in zip(sites,h))==0:
            terms[sum(v!=0 for v in h)] += prod(CO[v] for v in h)
    assert terms == {0:32,4:16,5:-72}
    assert Fraction(sum(terms.values()),2**len(sites)) == Fraction(-3,4)


def evaluate(p,rho,direct=False):
    assert p >= 13 and prime(p)
    def line(form):
        a,b,c = (x%p for x in form)
        if a or b:
            scale = pow(a or b,-1,p)
            return tuple(x*scale%p for x in (a,b,c))

    def intersection(e,f):
        a,b,c = e
        d,h,i = f
        det = (a*h-b*d)%p
        if det:
            inv = pow(det,-1,p)
            return ((b*i-c*h)*inv%p,(c*d-a*i)*inv%p)

    def kernel_size(form,flat):
        """Number of parameters in flat where the affine equation form=0."""
        a,b,c = form
        if len(flat)==2:
            x,y=flat
            return int((a*x+b*y+c)%p==0)
        if not a%p and not b%p:
            return (p**2 if not flat else p) if c%p==0 else 0
        if not flat:
            return p
        d,e,f=flat
        if (a*e-b*d)%p:
            return 1
        return p if (a*f-c*d)%p==0 and (b*f-c*e)%p==0 else 0

    def profile(forms,flat):
        size = 1 if len(flat)==2 else p if flat else p*p
        distinct=[]
        for f in forms:
            if all(kernel_size(integer_mix((f,g),(1,-1)),flat)!=size for g in distinct):
                distinct.append(f)
        for tri in combinations(distinct,3):
            for center in range(3):
                if kernel_size(integer_mix(tri,[2 if i==center else -1 for i in range(3)]),flat)==size:
                    return None
        return tuple(distinct)

    @cache
    def moment(shape,flat):
        if shape is None: return 0
        total=sum(w*kernel_size((a,b,c),flat) for a,b,c,w in waves(shape))
        return (rho/2)**len(shape)*total

    def region_sum(forms):
        equations=[integer_mix(pair,(1,-1)) for pair in combinations(forms,2)]
        equations += [integer_mix(tri,tuple(2 if i==j else -1 for i in range(3)))
                      for tri in combinations(forms,3) for j in range(3)]
        assert all(any(c%p for c in eq) for eq in equations)
        lines = sorted({h for eq in equations if (h:=line(eq)) is not None})
        points = defaultdict(set)
        for e,f in combinations(lines,2):
            t=intersection(e,f)
            if t is not None:
                points[t].update((e,f))
        full = profile(forms,())
        shapes = {e:profile(forms,e) for e in lines}
        total = moment(full,())
        for e in lines:
            total += moment(shapes[e],e)-moment(full,e)
        for t, incident in points.items():
            total += (moment(profile(forms,t),t)+(len(incident)-1)*moment(full,t)
                      -sum(moment(shapes[e],t) for e in incident))
        if direct:
            check=sum(moment(profile(forms,(x,y)),(x,y)) for x in range(p) for y in range(p))
            assert total==check
        return total / (p*p)

    singles = [region_sum((ZERO,J,(r,0,t))) for r,t,_ in FEATURES]
    C = sum(w for _,_,w in FEATURES)
    value = rho*C*C-2*C*sum(w*s for (_,_,w),s in zip(FEATURES,singles))/rho**2
    for i,(r,t,w) in enumerate(FEATURES):
        for j,(s,u,z) in enumerate(FEATURES):
            if i>j: continue
            weight=w*z*(1 if i==j else 2)
            value += weight*region_sum((ZERO,J,(r,0,t),K,(0,s,u)))/rho**4
    return value/rho


if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--prime",type=int,default=2**89-1)
    parser.add_argument("--rho",type=Fraction,default=Fraction(1,10000))
    parser.add_argument("--direct",action="store_true")
    args=parser.parse_args()
    five_site_obstruction()
    value=evaluate(args.prime,args.rho,args.direct)
    print(f"p={args.prime} rho={args.rho} L(P²)/rho={value} ({float(value):.12g})")
