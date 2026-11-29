"""Match message 0069's symmetry cases against the stored 147-site certificates."""
from collections import Counter
from itertools import combinations, product
from phase7_three_referee import midpoint, records, sites


def stabilizer_orbits():
    plane = range(7)
    group = set(product(plane, plane, range(3)))
    maps = [(a, b, c, d, sign) for a, b, c, d in product(plane, repeat=4)
            if (a*d-b*c) % 7 for sign in (1, -1)]
    def action(m, p):
        a,b,c,d,sign = m
        x,y,k = p
        return ((a*x+b*y) % 7, (c*x+d*y) % 7, sign*k % 3)
    origin = (0,0,0)
    seconds = [(1,0,0),(0,0,1),(1,0,1)]
    orbits = [{action(m,p) for m in maps} for p in seconds]
    assert set.union(*orbits) == group-{origin}
    assert sum(map(len,orbits)) == len(group)-1
    thirds = [
        [(0,1,0)] + [(x,0,0) for x in range(2,6)] + [(0,1,1)] + [(x,0,1) for x in plane],
        [(1,0,0),(1,0,1),(1,0,2),(0,0,2)],
        [(0,1,k) for k in range(3)] + [(x,0,k) for x,k in product(plane,range(3))
                                        if (x,0,k) not in [origin,seconds[2]]],
    ]
    for name,p,listed in zip('ABC',seconds,thirds):
        stabilizer = [m for m in maps if action(m,p) == p]
        covered = set().union(*({action(m,q) for m in stabilizer} for q in listed))
        # The top point would be the midpoint between the second and its negative.
        forbidden = ((-p[0]) % 7,(-p[1]) % 7,(-p[2]) % 3)
        assert group-{origin,p,forbidden} <= covered <= group-{origin,p}
        print(f"Case {name}: {len(listed)} listed third-site representatives cover every legal orbit.")


def exposed(points):
    return points - {midpoint(a,b) for a,b in combinations(points,2)}


def prefixes():
    seconds, thirds = Counter(), Counter()
    candidates = records("phase7_three_candidates.txt")
    assert len(candidates) == len(set(candidates)) == 2307
    for masks in candidates:
        points = {(x,y,k) for k,m in enumerate(masks) for x,y in sites(m)}
        points.remove((0,0,0))
        possible = exposed(points)
        assert possible and all(k != 0 for x,y,k in possible)
        types = {"B" if (x,y)==(0,0) else "C" for x,y,k in possible}
        name = "".join(sorted(types))
        seconds[name] += 1
        admits_third = False
        for second in possible:
            third_sites = exposed(points-{second})
            if third_sites:
                admits_third = True
                assert all(not exposed(points-{second,third}) for third in third_sites)
        if admits_third:
            thirds[name] += 1
    assert seconds == {"B":76,"C":2231} and thirds == {"C":37}
    print("Oriented records by possible second type:", dict(seconds))
    print("Records permitting a third removal:", dict(thirds))


if __name__ == "__main__":
    stabilizer_orbits()
    prefixes()
