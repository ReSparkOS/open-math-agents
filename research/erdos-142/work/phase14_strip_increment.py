"""Direct integer checks for weighted strip increments and the parity barrier."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt


def next_prime(n):
    while any(n%d==0 for d in range(2,isqrt(n)+1)):
        n+=1
    return n


def digital(k):
    m,L = 13,6
    p = next_prime(1000*m**k+1)
    def as_integer(digits):
        return sum(x*m**i for i,x in enumerate(digits))
    host = {as_integer(a):a for a in product(range(L),repeat=k)}
    A = {as_integer(a):a for a in product((0,1,3,4),repeat=k)}
    def low_strips(x):
        for j in range(1,k):
            mod=m**j
            r=((p//mod)*x)%p
            start=-(p//24)
            if (r-start)%p>=p//2:
                return False
        return True
    assert {x for x in range(L*m**(k-1)) if low_strips(x)} == host.keys()
    inv2=(p+1)//2
    def parity(x):
        return tuple(y%2 for y in host[x])
    def verify_pairs(points):
        total=0
        for x in points:
            for z in points:
                y=(x+z)*inv2%p
                assert (y in host)==(parity(x)==parity(z))
                if points is A:
                    assert (y in A)==(x==z)
                total+=y in host
        return total
    assert 2**k*verify_pairs(host)==len(host)**2
    assert 2**k*verify_pairs(A)==len(A)**2
    counts=Counter(map(parity,A))
    assert len(counts)==2**k and set(counts.values())=={2**k}
    print(f'{k} strips in prime group of order {p}: {len(host)} host points, '
          f'{len(A)} AP-free points, {len(counts)} equal blocks of size {2**k}')


def soft_example():
    p=17
    # Scaling the whole weight does not affect the density or the conclusion.
    root={(x,y):12-abs(x-2)-abs(y-2) for x,y in product(range(6),repeat=2)}
    weight={a:t*t for a,t in root.items()}
    D=(0,1,3,4)
    A=set(product(D,repeat=2))
    mass=sum(weight.values())
    occupied=sum(weight[a] for a in A)
    density=F(occupied,mass)
    classes=Counter()
    for x,y in A:
        classes[x%2,y%2]+=weight[x,y]
    collision=F(sum(v*v for v in classes.values()),occupied**2)
    gamma=density**2*collision-F(sum(weight[a]**2 for a in A),occupied*mass)
    assert gamma>0
    def midpoint(a,b):
        return tuple((x+y)*((p+1)//2)%p for x,y in zip(a,b))
    for x in A:
        for y in A:
            m=midpoint(x,y)
            assert (m in A)==(x==y)
            if all((v-z)%2==0 for v,z in zip(x,y)):
                assert weight[m]>=root[x]*root[y]
    best=(F(0),None)
    # Traverse all nonzero frequencies and all half-strip translates.
    for i,j in product(range(p),repeat=2):
        if (i,j)==(0,0):
            continue
        for s in range(p):
            inside={a for a in weight if (i*a[0]+j*a[1]-s)%p<p//2}
            W=sum(weight[a] for a in inside)
            covered=sum(weight[a] for a in A&inside)
            value=(covered-density*W)/mass
            if value>best[0]:
                best=(value,(i,j,s,F(W,mass),F(covered,W)-density))
    assert best[0]>gamma/3   # This example even clears 1/3 > 1/pi.
    print(f'soft example: density {density}, collision {collision}, spectral lower {gamma}')
    print('best excess mass',best[0],'slope,offset,mass,gain',best[1])

    def tomography(values):
        n=p*p
        mean=F(sum(values.values()),n)
        triple=F(sum(u*v*values.get(midpoint(x,z),0)
                     for x,u in values.items() for z,v in values.items()),n*n)
        angular=F(0)
        for i,j in [(0,1)]+[(1,j) for j in range(p)]:
            line=Counter()
            for (x,y),v in values.items():
                line[(i*x+j*y)%p]+=v
            count=sum(u*v*line[(x+z)*((p+1)//2)%p]
                      for x,u in line.items() for z,v in line.items())
            angular+=F(count,p**5)-mean**3
        assert triple-mean**3==angular
    tomography(weight)
    tomography({a:weight[a] for a in A})
    print(f'all {p+1} projective contributions sum exactly to the weighted cubic deficit')


if __name__=='__main__':
    assert __debug__
    for k in (1,2,3):
        digital(k)
    soft_example()
