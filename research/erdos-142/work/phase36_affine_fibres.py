"""Check the symmetric fibre-row count with arbitrary slopes and deleted sites."""
from fractions import Fraction as F
from itertools import product


def count(d, m, slopes, holes):
    # Cube Q has coordinates -2m,...,2m; both perturbations have -m,...,m.
    local = list(product(range(-m,m+1), repeat=d))
    accepted = signed = 0
    for u in local:
        for s in local:
            x = tuple(a-b for a,b in zip(u,s))
            z = tuple(a+b for a,b in zip(u,s))
            error = sum(ax*i+az*j-2*ay*h
                        for (ax,ay,az,i,h,j) in zip(*slopes,x,u,z))
            if error <= 0:
                signed += 1
                if x not in holes[0] and u not in holes[1] and z not in holes[2]:
                    accepted += 1
    # Every site marginal has probability at most 1/|local|.
    total = len(local)**2
    assert 2*signed >= total
    assert F(accepted,total) >= F(1,2)-F(sum(map(len,holes)),len(local))
    return F(accepted,total)


def one_dimension():
    slopes = [-4,-1,0,2,5]
    holes = [-1,0,1]
    best = F(1)
    checked = 0
    for a,b,c in product(slopes,repeat=3):
        for i,j,k in product(holes,repeat=3):
            best = min(best, count(1,4,((a,),(b,),(c,)),({(i,)},{(j,)},{(k,)})))
            checked += 1
    print("1D slope and hole combinations",checked,"smallest surviving fraction",best)


def two_dimensions():
    slopes = ((-3,4),(2,-5),(7,1))
    holes = ({(-1,0),(2,1)}, {(0,0),(1,1)}, {(-1,1),(3,3)})
    value = count(2,3,slopes,holes)
    print("2D independent fibre slopes with six deletions: fraction",value)


if __name__ == "__main__":
    one_dimension()
    two_dimensions()
