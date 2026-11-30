"""Exact progression mass for circle unions. Run with Python; no dependencies."""
from fractions import Fraction


def progression_mass(cells):
    """Integrate via two independent endpoints and their two possible midpoints."""
    side = len(cells)
    occupied = [i for i, hit in enumerate(cells) if hit]
    total = 0
    for i in occupied:
        for j in occupied:
            for tag in (0, 1):
                site, split = divmod(i+j+tag*side, 2)
                if split:
                    # The diagonal separating midpoint cells splits the square equally.
                    total += cells[site % side] + cells[(site+1) % side]
                else:
                    total += 2*cells[site % side]
    return Fraction(total, 4*side**2)


def verify():
    count = intervals = 0
    for side in range(1, 11):
        for mask in range(1, 2**side):
            cells = [(mask >> j) & 1 for j in range(side)]
            components = max(1, sum(hit and not cells[j-1] for j, hit in enumerate(cells)))
            p = Fraction(sum(cells), side)
            mass = progression_mass(cells)
            assert mass >= p**2/(2*components)
            assert mass >= p*(2*p-1)
            if components == 1:
                assert mass == (p**2 + max(0, 2*p-1)**2)/2
                intervals += 1
            count += 1
    for N in range(4, 201):
        triples = sum(N-2*j for j in range(1, (N-1)//2+1))
        assert triples == (N-1)**2//4
        assert 16*triples >= N**2
    print(f"{count} nonempty circle unions, including {intervals} single intervals: verified")
    print("integer progression counts verified for N=4,...,200")


if __name__ == "__main__":
    verify()
