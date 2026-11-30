"""Exact controls for the mixed-radix, bounded-gain example."""
from collections import Counter
from fractions import Fraction


def digit_box(radices, alphabets):
    values = [0]
    place = 1
    for radix, alphabet in zip(radices, alphabets, strict=True):
        values = [x + digit*place for x in values for digit in alphabet]
        place *= radix
    return values, place


def counts(points, other, modulus):
    return Counter((x-y) % modulus for x in points for y in other)


def direct(s, n):
    b, a = 4*s+1, 2*s+1
    bases = [3]*3 + [b]*n
    points, modulus = digit_box(bases, [[0,1]]*3 + [range(a)]*n)
    x, _ = digit_box(bases, [[0]]*3 + [[0,2*s]]*n)
    shift = 27*s*sum(b**i for i in range(n))
    y = [(u+shift) % modulus for u in x]
    profile = counts(points, points, modulus)
    unit = Fraction(modulus, len(points)**2)
    for t, hits in profile.items():
        u, expected = t, 1
        for radix in bases:
            half = (radix-1)//2
            digit = (u+half) % radix-half
            expected *= half+1-abs(digit)
            u = (u-digit)//radix
        assert hits == expected
    def energy(endpoint):
        return unit*sum(hits*profile[t] for t, hits in counts(endpoint,endpoint,modulus).items())/len(endpoint)**2
    exact_energy = Fraction(27,8)*(1+Fraction(s,a*a))**n
    assert energy(x) == energy(y) == exact_energy
    occupied = set(points)
    aps = sum((2*middle-left) % modulus in occupied for middle in points for left in points)
    assert Fraction(modulus*aps, len(points)**3) == Fraction(3,4)**3*Fraction(b*((s+1)**2+s*s),a**3)**n
    assert min(profile[t]*unit for t in counts(x,y,modulus)) >= Fraction(27,8)*Fraction(b*s,a*a)**n
    return modulus


def all_cross_shifts(s, n):
    b, a = 4*s+1, 2*s+1
    # Keep the minimum product at each outgoing carry.
    best = {0: Fraction(1)}
    for _ in range(n):
        nxt = {}
        for incoming, old in best.items():
            for raw in (-3*s,-s,s):
                v = raw + incoming
                digit = (v+2*s) % b-2*s
                outgoing = (v-digit)//b
                assert outgoing in (-1,0) and abs(digit) <= s+1
                value = old*Fraction(b*(a-abs(digit)),a*a)
                if outgoing not in nxt or value < nxt[outgoing]:
                    nxt[outgoing] = value
        best = nxt
    assert Fraction(27,8)*min(best.values()) > 3
    assert Fraction(27,8)*(1+Fraction(s,a*a))**n < 6


if __name__ == "__main__":
    moduli = [direct(s,n) for s,n in [(1,1),(2,1),(1,2),(3,2),(20,1)]]
    for n in [1,2,5,13,30]:
        all_cross_shifts(20*n,n)
    print("direct checks at moduli",moduli)
    print("every cross-shift exceeds 3 and both energies are below 6 in dimensions 1,2,5,13,30")
