"""Exact four-cycle and the reported witness for Claude's board message 0086."""

from fractions import Fraction as F


def lower_rep(point):
    x, y, z = point
    if z > F(1,2):
        x = (x-F(1,2)) % 1
    assert F(1,2) < x < 1 and 0 < y < 1
    assert F(2,3) < x+y < F(7,6)
    return x,y


def original_height(point):
    x,y = lower_rep(point)
    z = point[2]
    return 86400*(x+y)**2 + 6*(x % F(1,2))**2 + 4*z*z


def main():
    cycle = [tuple(F(i,8) for i in p)
             for p in ((5,1,1),(7,1,3),(1,1,5),(3,1,7))]
    for i, middle in enumerate(cycle):
        lower_rep(middle)
        a,c = cycle[(i-1)%4], cycle[(i+1)%4]
        assert a != c and all((x+z-2*y)%1 == 0 for x,y,z in zip(a,middle,c))
    print("Four distinct sites, each a midpoint of its two neighbours.")

    a = F(13,24),F(1,6),F(1,24)
    b = F(5,48),F(5,48),F(13,24)
    c = F(2,3),F(1,24),F(1,24)
    assert tuple(x+z-2*y for x,y,z in zip(a,b,c)) == (1,0,-1)
    residual = original_height(a)+original_height(c)-2*original_height(b)
    residual -= sum((x-z)**2 for x,z in zip(a,c))
    assert residual == -F(445,192)
    print("Posted single-height residual:", residual)


if __name__ == "__main__":
    assert __debug__
    main()
