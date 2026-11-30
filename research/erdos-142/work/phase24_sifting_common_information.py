"""Exact finite checks of the witness construction on a prime cycle."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt, prod


def Fourier_given(coordinates, prime, frequencies, kappa):
    """Physical frequency and the frequency of each independent phase mod 5."""
    poly = {(0, (0,) * len(coordinates)): Q(1)}
    for j, i in enumerate(coordinates):
        out = defaultdict(Q)
        for (freq, mark), value in poly.items():
            for k in range(-2, 3):
                tag = list(mark)
                tag[j] = (tag[j] - k) % 5
                out[(freq + frequencies[i] * k) % prime, tuple(tag)] += value * (kappa if k else 1)
        poly = out
    return poly


def Fourier_difference(coordinates, prime, frequencies, v):
    coeff = {0: Q(1)}
    for i in coordinates:
        out = defaultdict(Q)
        for freq, val in coeff.items():
            for k in range(-2,3):
                out[(freq + k*frequencies[i]) % prime] += val * (v if k else 1)
        coeff = out
    return coeff


def check_prime():
    p, base, d, r = 65537, 16, 4, 2
    assert all(p % n for n in range(2, isqrt(p)+1))
    freq = [base**i for i in range(d)]
    kappa = Q(1,8)
    v = kappa**2
    sets = list(combinations(range(d), r))
    polys = []
    T = {(k * x) % p: 1 for x in freq for k in (-2,-1,1,2)}
    T2 = defaultdict(int)
    for x,y in product(T,T):
        T2[(x+y) % p] += T[x]*T[y]
    for S in sets:
        f = Fourier_given(S, p, freq, kappa)
        assert [(k,c) for (k,z),c in f.items() if k == 0] == [(0,Q(1))]
        assert [(k,c) for (k,z),c in f.items() if not any(z)] == [(0,Q(1))]
        joint = defaultdict(Q)
        for (i,z),c in f.items():
            for (j,w),b in f.items():
                if all((x+y) % 5 == 0 for x,y in zip(z,w)):
                    joint[i,j] += c*b
        q = Fourier_difference(S,p,freq,v)
        assert joint == {(k, -k%p):value for k,value in q.items()}
        polys.append(q)
        mean = sum(c*q.get(-i%p,0) for i,c in T.items())
        variance = sum(c*q.get(-i%p,0) for i,c in T2.items())-mean**2
        assert mean == 4*v*r
        assert variance == 4*d+r*(6*v-16*v*v)
    b0 = 1+4*v*v
    for (S,q),(R,h) in product(zip(sets,polys),repeat=2):
        overlap=sum(c*h.get(-k%p,0) for k,c in q.items())
        assert overlap == b0**len(set(S)&set(R))
    ex = sum(b0**len(set(S)&set(R)) for S,R in product(sets,repeat=2))/len(sets)**2
    assert ex <= (1+(b0-1)*Q(r,d))**r
    # Reproduce the conditional variance by summing characters in the actual finite group.
    print(f"Prime {p}; {len(sets)} two-coordinate supports; all {len(sets)**2} overlap identities exact.")
    print("Score mean",mean,"variance",variance,"mean overlap second moment",ex)


def check_size_bias():
    """Enumerate each possible subset, not draws from a simulation."""
    probabilities = list(map(Q,("1/9","1/4","1/3","1/2")))
    n = len(probabilities)
    p_sum = sum(probabilities)
    marginal = [Q(0)]*n
    size_law = [Q(0)]*(n+1)
    for flag in product((0,1),repeat=n):
        size=sum(flag)
        base=prod(p if b else 1-p for p,b in zip(probabilities,flag))
        modified=base*size/p_sum
        size_law[size]+=modified
        if size:
            for i,b in enumerate(flag):
                marginal[i]+=modified*b/size
    assert size_law[0] == 0 and sum(size_law) == 1
    assert marginal == [p/p_sum for p in probabilities]
    print("All",2**n,"endpoint subsets; recovered probabilities",*[str(x) for x in marginal])


def check_support_bound():
    checks=0
    for d in range(1,21):
        for r in range(d+1):
            for b in (Q(3),Q(1025,1024)):
                value=sum(comb(r,k)*comb(d-r,r-k)*b**k for k in range(r+1)
                          if 0<=r-k<=d-r)/comb(d,r)
                assert value <= (1+(b-1)*Q(r,d))**r
                checks += 1
    print("Exact hypergeometric generating-function bounds",checks)


if __name__=="__main__":
    check_prime()
    check_size_bias()
    check_support_bound()
