"""Rational enclosure of the full limiting tile with one slanted corner cut.

This checks area at zero trim and zero score slack. Positive-parameter
approximation and progression-freeness are accounted for separately.
"""

from fractions import Fraction as F


d, L = F(17, 56), F(49, 80)
h = L - d
D = F(1, 2) - h
T = F(1, 4) - d/2
v = min((d-T)/2, D/2)
H = h + v
t = (h-D)/2
line_c, line_s = F(5693, 10000), F(5, 4)
line_start = (line_c-F(1, 2))/line_s


def log_bounds(y):
    """Enclose log(y), y>=1, by the positive atanh expansion."""
    z = (y-1)/(y+1)
    assert 0 <= z < 1
    terms = 20
    lower = 2*sum(z**(2*k+1)/(2*k+1) for k in range(terms))
    upper = lower + 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lower, upper


def lower_guard():
    # First guard residual at a=line_c-line_s*n. Verify the minimum of its
    # upward quadratic, proving a strict bound including its tangency point.
    linear = 2*(L-line_c)+D*line_s-L
    first_min = (L-line_c)*D-linear**2/(8*line_s)
    assert first_min == F(1892511, 784000000000) > 0
    linear2 = L-1+T+D-h
    assert (L-F(1, 2))*D-linear2**2/8 == F(243, 313600) > 0
    assert -linear2/4 == F(57, 560)

    first_start = (L-F(1, 2))*D/(1-L)
    first_end_a = L-L*t/(D+2*t)
    assert line_start < first_start < t
    # Convex first boundary a=L-L*n/(D+2n) lies below its chord.
    gap_left = F(1, 2)-(line_c-line_s*first_start)
    gap_right = first_end_a-(line_c-line_s*t)
    assert gap_left > 0 and gap_right > 0
    upper_loss = ((first_start-line_start)*gap_left/2
                  +(t-first_start)*max(gap_left, gap_right))*3/4
    assert upper_loss == F(79344603, 753424000000000) < F(1054, 10**10)
    return upper_loss


def roof_integral(end):
    # Integrate the physical doubled-coordinate roof R(a).
    edges = [F(0), T, T+v, L-H, end]
    values = [h, h, H, H, L-end]
    assert edges == sorted(edges)
    return sum((r-l)*(f+g)/2 for l, r, f, g in zip(
        edges, edges[1:], values, values[1:]))


def zero_lower_integral(left, right, offset, slope):
    # Integrand (offset+slope*a)*(L-a)/(L-a/2). Elementary division
    # yields the polynomial primitive below minus a positive log ratio.
    def poly(x):
        return (2*offset+2*L*slope)*x+slope*x*x
    coeff = 2*L*(offset+2*L*slope)
    lo, hi = log_bounds((2*L-left)/(2*L-right))
    return poly(right)-poly(left)-coeff*hi, poly(right)-poly(left)-coeff*lo


def whole_limit():
    old_A = F(3, 4)-d/2
    old_c = (3-L)/2
    old = (F(1, 4)-(old_A-F(1, 2))**2)/2+(old_c-1)/2
    # The removed corner is entirely below the sloping right face of the
    # odd sheet and beyond the support of the zero patch.
    zero_end = 2*(L-H)
    assert t < L-F(1, 2) and zero_end < line_c-line_s*t
    triangle = (t-line_start)*(F(1, 2)-line_c+line_s*t)/2
    odd = (roof_integral(F(1, 2))-triangle)/2
    assert 2*T < 2*(T+v) < zero_end < F(1, 2)
    # The threshold is g(a)*(L-a)/(L-a/2); g never exceeds the uncut
    # roof before its descending branch. On the descending branch the
    # region is nonempty iff g(a)<L-a/2, ending at zero_end.
    lower = upper = F(0)
    for left, right, base, slope in (
            (F(0), 2*T, h, F(0)),
            (2*T, 2*(T+v), h-T, F(1, 2)),
            (2*(T+v), zero_end, H, F(0))):
        lo, hi = zero_lower_integral(left, right, base, slope)
        lower += lo
        upper += hi
    total_lo = old+odd+(roof_integral(zero_end)-upper)/4
    total_hi = old+odd+(roof_integral(zero_end)-lower)/4
    assert total_hi-total_lo < F(1, 10**16)
    return total_lo, total_hi


def nonlinear_limit(linear_lo, linear_hi):
    """Replace the affine triangle by the exact first-branch clipped area."""
    first_start = (L-F(1, 2))*D/(1-L)
    triangle = (t-line_start)*(F(1, 2)-line_c+line_s*t)/2
    log_lo, log_hi = log_bounds((D+2*t)/(D+2*first_start))
    # Integral from first_start to t of (1-L)/2-LD/(2(D+2n)).
    common = (1-L)*(t-first_start)/2
    cut_lo = common-L*D*log_hi/4
    cut_hi = common-L*D*log_lo/4
    assert 0 < cut_lo <= cut_hi < triangle
    return linear_lo+(triangle-cut_hi)/2, linear_hi+(triangle-cut_lo)/2


def print_bounds(name, lo, hi):
    digits = 13
    scale = 10**digits
    lower = lo.numerator*scale//lo.denominator
    upper = (hi.numerator*scale+hi.denominator-1)//hi.denominator
    print(f"{name}: 0.{lower:0{digits}d} < area < 0.{upper:0{digits}d}")


if __name__ == "__main__":
    loss = lower_guard()
    lo, hi = whole_limit()
    print("Area-loss bound relative to the nonlinear guard:", loss)
    print_bounds("Full linear-corner limiting area", lo, hi)
    print_bounds("Full nonlinear-corner limiting area", *nonlinear_limit(lo, hi))
