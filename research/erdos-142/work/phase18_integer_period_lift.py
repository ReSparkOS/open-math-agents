"""Direct finite checks for passing from residue classes to signed integer shifts."""
from collections import Counter
from fractions import Fraction as F


def verify(period, pieces, repeats):
    length = period*repeats
    points = [i for i in range(length) if i % period in pieces]
    occupied = set(points)
    a = F(len(pieces),period)
    cyclic_pairs = Counter((x-y) % period for x in pieces for y in pieces)
    signed_pairs = Counter(x-y for x in points for y in points)
    density_of_pairs = lambda t: F(cyclic_pairs[t % period],period*a*a)
    for t in range(1-length,length):
        direct = F(signed_pairs[t],length*a*a)
        expected = (1-F(abs(t),length))*density_of_pairs(t)
        assert 0 <= direct <= density_of_pairs(t)
        assert abs(direct-expected) <= 1/(repeats*a*a)
    cyclic_ap = sum((2*y-x) % period in pieces for x in pieces for y in pieces)
    signed_ap = sum(2*y-x in occupied for x in points for y in points)
    assert signed_ap <= repeats**2*cyclic_ap
    sid = {0,2,3}
    copies = [x for x in range((repeats//2)*period) if x % period in sid]
    cyclic_energy = sum(density_of_pairs(x-y) for x in sid for y in sid)/len(sid)**2
    projected = sum(density_of_pairs(x-y) for x in copies for y in copies)/len(copies)**2
    signed = sum(F(signed_pairs[x-y],length*a*a) for x in copies for y in copies)/len(copies)**2
    assert projected == cyclic_energy and signed <= projected
    return length


if __name__=="__main__":
    sizes = [verify(7,{0,1,3},8), verify(11,{0,2,5,8},13), verify(13,{0,1,3,9},9)]
    print("signed pair counts, AP comparison, and projected energies verified at lengths", sizes)
