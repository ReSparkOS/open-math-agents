"""Haar mass of two copies of the 358-cell planar tile sharing their x coordinate."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path
from phase30_ridge_polygon_referee import raw_data, area_audit


def integrals(cells):
    knots = sorted({Q(0), Q(1)} | {x for cell in cells for x in cell[:2]})
    area = second = peak = Q(0)
    for l, r in zip(knots, knots[1:]):
        pieces = [cell for cell in cells if cell[0] < (l+r)/2 < cell[1]]
        slope = sum(z[4]-z[2] for z in pieces)
        intercept = sum(z[5]-z[3] for z in pieces)
        left, right = slope*l+intercept, slope*r+intercept
        assert 0 <= min(left, right) <= max(left, right) <= Q(1, 2)
        peak = max(peak, left, right)
        area += (r-l)*(left+right)/2
        second += (r-l)*(left*left+left*right+right*right)/3
    return area, second, peak


def pair_integral(cells):
    total = Q(0)
    for i, p in enumerate(cells):
        for j, q in enumerate(cells[:i+1]):
            l, r = max(p[0], q[0]), min(p[1], q[1])
            if l >= r:
                continue
            a, b = p[4]-p[2], p[5]-p[3]
            c, d = q[4]-q[2], q[5]-q[3]
            answer = a*c*(r**3-l**3)/3 + (a*d+b*c)*(r*r-l*l)/2 + b*d*(r-l)
            total += answer if i==j else 2*answer
    return total


def mixed_moment(cells, d):
    """Integrate f(x) f(d*x) using the affine section formulas in each refinement."""
    regular = {Q(0), Q(1)} | {x for cell in cells for x in cell[:2]}
    knots = sorted(regular | {(i+x)/d for i in range(d) for x in regular})
    ans = Q(0)
    for l, r in zip(knots, knots[1:]):
        mid = (l+r)/2
        piece = d*mid//1
        def endpoints(t, u):
            take = [z for z in cells if z[0] < (t+u)/2 < z[1]]
            af, cf = sum(z[4]-z[2] for z in take), sum(z[5]-z[3] for z in take)
            return af*t+cf, af*u+cf
        a, b = endpoints(l, r)
        c, e = endpoints(d*l-piece, d*r-piece)
        ans += (r-l)*(2*a*c+a*e+b*c+2*b*e)/6
    return ans


def full_vertical_plateau(cells):
    left, right = Q(273, 500), Q(18, 31)
    assert not any(left < x < right for z in cells for x in z[:2])
    take = [z for z in cells if z[0] < (left+right)/2 < z[1]]
    assert sum(z[4]-z[2] for z in take) == 0
    assert sum(z[5]-z[3] for z in take) == Q(1, 2)
    assert left < Q(9, 16) < right


def display(value):
    return Decimal(value.numerator)/Decimal(value.denominator)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    cells, stated = raw_data(root / "outputs/RidgeAreaFineWindow.lean")
    theta, volume, peak = integrals(cells)
    assert len(cells) == 358 and theta == stated == area_audit(cells)
    full_vertical_plateau(cells)
    twice = mixed_moment(cells, 2)
    assert 0 < twice < theta/2
    assert pair_integral(cells) == volume == mixed_moment(cells, 1)
    assert theta > Q(1,4) and theta**2 < volume < theta/2
    def thousandths(x, digits):
        return Q((x*10**digits).numerator//(x*10**digits).denominator, 10**digits)
    prec = 12
    step = Q(1, 10**prec)
    with localcontext() as ctx:
        ctx.prec = 55
        approx = display(theta)*display(theta).sqrt()
        lower = Q(int(approx*10**prec), 10**prec)
    assert lower**2 <= theta**3 < (lower+step)**2
    print("Trapezoids:", len(cells))
    print("Planar area:", theta)
    print("Supremum of vertical section lengths (one-sided limits):", peak)
    print("Vertical length is identically 1/2 on (273/500, 18/31).")
    print("Exact shared-coordinate volume:", volume)
    print("Exact degree-two linked-coordinate volume:", twice)
    for label, low in (("shared-coordinate volume", thousandths(volume, prec)),
                       ("degree-two linked-coordinate volume", thousandths(twice, prec)),
                       ("theta/2", thousandths(theta/2, prec)),
                       ("theta^(3/2)", lower)):
        print(f"{label}: [{display(low):.{prec}f}, {display(low+step):.{prec}f})")

