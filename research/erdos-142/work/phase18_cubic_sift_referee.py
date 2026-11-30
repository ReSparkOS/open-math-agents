"""Exact rational checks for the sparse ternary product and subspace estimate.

Run with Python's standard library: python work/phase18_cubic_sift_referee.py
"""
from fractions import Fraction as Q
from itertools import combinations, product


def mean(values):
    values=list(values)
    return sum(values)/Q(len(values))


def corr(f):
    return [mean(f[x]*f[(x+t)%3] for x in range(3)) for t in range(3)]


def conv(f,g):
    return [mean(f[x]*g[(z-x)%3] for x in range(3)) for z in range(3)]


def check_coordinate(root_m):
    m=root_m**2
    s,v=Q(1,m),Q(1,2*root_m)
    chi=(2,-1,-1)
    f=[1-s*x for x in chi]
    g=[1+v*x for x in chi]
    rf,rg=corr(f),corr(g)
    H=conv(rf,rg)
    tau=s*s*v*v
    Z=1+2*tau
    assert rf==[1+s*s*x for x in chi] and rg==[1+v*v*x for x in chi]
    assert H==[1+tau*x for x in chi]
    assert mean(f[x]*f[(x+t)%3]*f[(x-t)%3] for x,t in product(range(3),repeat=2))==1-2*s**3
    assert mean(a*a*b for a,b in zip(rf,rg))==1+4*tau+2*s**4+2*s**4*v*v
    assert mean(b*b for b in rg)==1+2*v**4
    # Directly sum the four-site joint measure to find each one-coordinate marginal.
    fprob=[Q(0)]*3
    gprob=[Q(0)]*3
    for x,y,t in product(range(3),repeat=3):
        mass=f[x]*f[(x+t)%3]*g[y]*g[(y+t)%3]/(27*Z)
        fprob[x]+=mass
        gprob[y]+=mass
    assert fprob==[f[i]*(1-s*v*v*chi[i])/(3*Z) for i in range(3)]
    assert gprob==[g[i]*(1+v*s*s*chi[i])/(3*Z) for i in range(3)]
    assert gprob[0]>=Q(1,3)
    assert max(abs(3*p-1) for p in fprob)<=4*s
    assert max(abs(3*p-1) for p in gprob)<=4*v
    for x in range(3):
        conditional_mean=mean(g[y]*chi[(x-y)%3] for y in range(3))
        conditional_var=mean(g[y]*(chi[(x-y)%3]-conditional_mean)**2 for y in range(3))
        assert conditional_mean == v*chi[x] and conditional_var <= Q(9,4)
        two_site=[f[y]*f[(y+x)%3]/rf[x] for y in range(3)]
        assert mean(two_site)==1
        assert max(abs(z-1) for z in two_site) <= (4*s+6*s**2)/(1-s**2)
        if m>=16:
            assert (4*s+6*s**2)/(1-s**2) <= Q(9,2)*s


def row_spaces(d):
    """Each F3 linear subspace given once by its reduced row echelon basis."""
    for k in range(d+1):
        for pivots in combinations(range(d),k):
            entries=[(r,j) for r,p in enumerate(pivots) for j in range(p+1,d) if j not in pivots]
            for digits in product(range(3),repeat=len(entries)):
                rows=[[int(j==p) for j in range(d)] for p in pivots]
                for (r,j),digit in zip(entries,digits):
                    rows[r][j]=digit
                yield rows


def check_subspaces():
    tau=Q(1,256)
    count=0
    for rows in row_spaces(4):
        total=Q(0)
        for coeff in product(range(3),repeat=len(rows)):
            word=[sum(c*row[j] for c,row in zip(coeff,rows))%3 for j in range(4)]
            total+=tau**sum(v!=0 for v in word)
        assert total<=(1+2*tau)**len(rows)
        count+=1
    assert count==212
    print("all 212 subspaces of F3^4 pass the exact weighted support estimate")


def check_finite_moment_margin():
    m=10**8
    d=m**3
    s,v=Q(1,m),Q(1,2*10**4)
    tau=s*s*v*v
    Z=1+2*tau
    Z2=1+4*tau+2*s**4+2*s**4*v*v
    # Binomial lower bound on the product mean; geometric upper bound on
    # the normalized variance, avoiding integers with 10^24 digits.
    mean_lo=1+2*d*tau+d*(d-1)*(2*tau)**2/2
    assert mean_lo>Q(81,50)
    u=Z2/Z**2-1
    assert 0<d*u<1
    variance_bound=1/(1-d*u)-1
    chebyshev=variance_bound/(1-Q(31,20)/mean_lo)**2
    assert chebyshev<Q(1,10000)
    t=Q(2,5)
    assert 1+t+t*t/2+t**3/6 > Q(381,256) and 6*t*t<1
    print("at m=10^8 the weighted probability R_F<=1.55 is below 1/10000")
    print("conditional core means, two-site densities, and strict energy margin verified")


if __name__=="__main__":
    for root_m in (2,3,4,5,10,16,50):
        check_coordinate(root_m)
    print("exact local AP, correlation, second moment and tilted marginal checks passed")
    check_subspaces()
    check_finite_moment_margin()
