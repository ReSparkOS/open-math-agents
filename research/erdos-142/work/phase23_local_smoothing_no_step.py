"""Exact nonconstant, nonuniform positive smoothing with a missing AP step."""

from fractions import Fraction


def check(p, k):
    a = {3*i+j for i in range(k) for j in (0,1)}
    overlap = [sum((x+t) % p in a for x in a) for t in range(p)]
    middle_count = lambda d: sum((x-d) % p in a and (x+d) % p in a for x in a)
    profile = [sum((x+i) % p in a for i in (-1,0,1)) for x in range(p)]
    explicit = [2 if 0<=x<=3*k-2 else int(x in (p-1,3*k-1)) for x in range(p)]
    assert profile == explicit
    kernel = (1,2,3,2,1)
    j = [sum(w*overlap[(t+i-2) % p] for i,w in enumerate(kernel)) for t in range(p)]
    assert j == [sum(profile[x]*profile[(x+t) % p] for x in range(p)) for t in range(p)]
    assert (middle_count(1),middle_count(3)) == (0,2*(k-2))
    assert j[0] == 12*k-2 and j[1] == 12*k-4 and min(j) == 0
    delta = [j[(t+1)%p]-j[t] for t in range(p)]
    assert max(map(abs,delta)) == 4
    variation = sum(x*x for x in delta)
    energy = sum(x*x for x in j)
    relative = Fraction(p * variation, p*energy-sum(j)**2)
    print(f"p={p}, blocks={k}, set size={len(a)}, C(1)={overlap[1]}, "
          f"AP middle counts at 1,3={middle_count(1)},{middle_count(3)}")
    print(f"J min,max={min(j)},{max(j)}, J(1)={j[1]}, max change=4; "
          f"raw squared L2 ratio={Fraction(variation,energy)}, "
          f"centered squared L2 ratio={relative}")
    if p == 127 and k == 20:
        assert relative == Fraction(119634,42583741)
        assert (variation,energy,sum(j)) == (1884,2303366,14400)


if __name__ == "__main__":
    for p,k in ((67,10),(127,20),(251,40)):
        check(p,k)
