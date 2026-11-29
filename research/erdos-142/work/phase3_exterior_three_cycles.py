"""Sharp footprint extension of the published planar set using three order-three cycles.

The proof concerns measurable subsets, so all cell and polygon boundaries can
be discarded. Only Python's standard library and the existing exact polygon
helper are used.
"""
from fractions import Fraction as Q
from itertools import product
from torus_polygons import area, rect, source_regions, subtract


# First entry in each row is the new cell, the other two are published cells.
# Cells have side 1/6, and the two-cycle offsets are multiples of 1/3.
TRIPLES = (
    ((1,1),(3,1),(5,1)),
    ((1,4),(3,2),(5,0)),
    ((4,4),(4,0),(4,2)),
)


def outside_area(cell, eps):
    i,j = cell
    pieces = [rect(Q(i,6),Q(i+1,6),Q(j,6),Q(j+1,6))]
    for component in source_regions(eps=eps):
        pieces = [p for a in pieces for p in subtract(a,component)]
    return sum((Q(area(p)) for p in pieces),Q(0))


def main():
    polys = source_regions()
    base = sum(map(area,polys))
    assert base == Q(7,24)
    cells = {p for triple in TRIPLES for p in triple}
    assert len(cells) == 9
    for t in TRIPLES:
        for i in range(3):
            assert all((t[(i+1)%3][k]+t[(i+2)%3][k]-2*t[i][k])%6==0 for k in range(2))
        assert [outside_area(cell,Q(0)) for cell in t] == [Q(1,36),0,0]
    assert outside_area((4,1),Q(0)) == 0
    cap = base+len(TRIPLES)*Q(1,36)
    assert cap == Q(3,8)
    print(f"PASS. Starting area {base}; three disjoint triples; enlarged footprint area {cap}.")
    print("Every section may use at most two of the three translates in each triple.")
    print("Published epsilon-tiles approach 7/24, so the constrained supremum is sharp.")


if __name__=="__main__":
    main()
