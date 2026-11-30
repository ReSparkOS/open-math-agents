"""Exact tests of the multiplicative coset bounds. Standard-library Python 3."""
from itertools import combinations
from math import isqrt
from fractions import Fraction


def is_prime(q):
    return q >= 2 and all(q % i for i in range(2, isqrt(q)+1))


def nonnegative_surd(integer, coefficient, q):
    """Test integer + coefficient*sqrt(q) >= 0 for nonnegative coefficient."""
    return integer >= 0 or integer**2 <= coefficient**2*q


def count_steps(q, subgroup, k, centered=False):
    shifts = (-1,1) if centered else range(1,k)
    return tuple(t for t in range(1,q) if
                 all((1+i*t)%q in subgroup for i in shifts))


def verify(q, m, upper_k=8):
    subgroup = {pow(x,m,q) for x in range(1,q)}
    assert len(subgroup)*m == q-1
    steps3 = count_steps(q,subgroup,3,centered=True)
    if m>=2:
        wanted = q+1-3*m-m*m
        assert nonnegative_surd(m*m*len(steps3)-wanted,(m-1)*(m-2),q)
        if q >= m**4:
            assert steps3
    output = []
    for k in range(3,min(q,upper_k)+1):
        t = k-1
        steps = count_steps(q,subgroup,k)
        correction = t*(m-1)*m**(t-1)-m**t+1
        main = q-t*m**(t-1)-m**t
        assert correction>=0
        assert nonnegative_surd(m**t*len(steps)-main,correction,q)
        output.append(len(steps))
    assert len(steps3)==output[0]   # Translate and rescale at any H-point.
    return output


def cap_size(points, modulus=None):
    points = tuple(sorted(points))
    edges = []
    for i,j,k in combinations(range(len(points)),3):
        a,b,c = points[i],points[j],points[k]
        defects = (a+c-2*b, a+b-2*c, b+c-2*a)
        if any((v%modulus if modulus else v)==0 for v in defects):
            edges.append((1<<i)|(1<<j)|(1<<k))
    for size in range(len(points),-1,-1):
        for chosen in combinations(range(len(points)),size):
            mask = sum(1<<i for i in chosen)
            if all(mask & edge != edge for edge in edges):
                return size


def verify_pruning():
    q,m = 29,2
    H = {pow(x,m,q) for x in range(1,q)}
    t = count_steps(q,H,4)[0]
    P = {(1+j*t)%q for j in range(4)}
    translates = [{h*x%q for x in P} for h in H]
    assert all(sum(x in block for block in translates)==4 for x in H)
    r4 = cap_size(range(4))
    actual = cap_size(H,q)
    assert 4*actual <= len(H)*r4
    print("q=29, m=2; k=4; step", t, "; r3(4)",r4,"; exact cap in H",actual,
          "; averaging bound",len(H)*r4//4)


def verify_shifted(q, shifts, orders, k, sweep):
    assert all((q-1)%m==0 for m in orders) and k*2<q
    vals = [tuple(pow((x+b)%q,(q-1)//m,q) for b,m in zip(shifts,orders))
            for x in range(q)]
    E = {(-b)%q for b in shifts}
    factors = [(b,v) for b in shifts for v in range(1-k,k) if v]
    for (b,v),(c,w) in combinations(factors,2):
        if v!=w:
            E.add((v*c-w*b)*pow(w-v,-1,q)%q)
    good = [x for x in range(q) if x not in E]
    total_order = 1
    for m in orders:
        total_order *= m
    W = total_order**(k-1)
    s = len(shifts)
    E0 = s + len(factors)*(len(factors)-1)//2
    assert len(E)<=E0
    # Use a rational upper enclosure of the error for an integer-only fixture.
    B = s*(k-1)*(isqrt(q)+2)+1+(k-1)*E0
    M = Fraction(q,W)
    anchors = good if sweep else [good[len(good)//3]]
    totals=[]
    for i in range(k):
        count = 0
        for x in anchors:
            changing = [j-i for j in range(k) if j!=i]
            value = vals[x]
            hits = sum(all(vals[(x+v*t)%q]==value and (x+v*t)%q not in E
                           for v in changing) for t in range(1,q))
            assert M-B<=hits<=M+B
            count += hits
        totals.append(count)
    if sweep:
        assert len(set(totals))==1
    print("shifted q",q,"orders",orders,"k",k,"exceptional anchors",len(E),
          "slot totals",totals)
    if M>B:
        bound = Fraction(E0,q)+Fraction(cap_size(range(k)),k)*(M+B)/(M-B)
        assert bound<1
        print("rigorous shifted survivor fraction bound",bound)


if __name__ == "__main__":
    samples = 0
    for q in range(3,200,2):
        if is_prime(q):
            for m in range(1,q):
                if (q-1)%m==0:
                    verify(q,m)
                    samples += 1
    print("All",samples,"prime/index pairs at odd primes below 200 passed.")
    for q,m in [(17,4),(29,2),(31,3),(41,2),(97,4),(65537,4)]:
        print("q",q,"m",m,"proper steps from 1 for k=3..9:",verify(q,m,9))
    verify_pruning()
    verify_shifted(257,(0,11),(2,4),4,True)
    verify_shifted(262147,(0,13),(2,2),3,False)
