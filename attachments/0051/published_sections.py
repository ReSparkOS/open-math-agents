"""Exact sections of the published planar set (source_regions, t = 2/3, eps -> 0 and eps = 1/10000) on each torus diagonal
a + b = c (mod 1), parametrised by the first coordinate a in [0, 1).  Reports the arcs, the total length, and whether a
full (length-1/2) section is a semicircle or a two-arc set E_b = (0, b) u (1/2, 1 - b) up to rotation/reflection."""
import sys  # noqa
from fractions import Fraction as Q
H = Q(1, 2)
def regions(t=Q(2, 3), eps=Q(0)):
    u = t + H; v = t + Q(3, 4)
    # region 1: a in [1/2, 1), b in [0, 1), t <= a + b <= u ; region 2: a in [1/2,1), b in [0,1/2), u+eps <= s <= v
    # region 3: a in [0,1/2), b in [1/2,1), u+eps <= s <= v, 2a + b >= 3/2 + eps
    return t, u, v, eps
def section(c, t=Q(2, 3), eps=Q(0)):
    t, u, v, eps = regions(t, eps)
    arcs = []
    for s in (c, c + 1):                      # the two ordinary levels of the torus diagonal
        # region 1
        if t <= s <= u:
            lo, hi = max(H, s - 1), min(Q(1), s)          # b = s - a in [0, 1)
            if lo < hi: arcs.append((lo, hi))
        if u + eps <= s <= v:
            lo, hi = max(H, s - H), min(Q(1), s)          # region 2: b = s - a in [0, 1/2)
            if lo < hi: arcs.append((lo, hi))
            lo, hi = max(Q(0), s - 1, Q(3, 2) + eps - s), min(H, s - H)   # region 3: b in [1/2, 1), a >= 3/2 + eps - s
            if lo < hi: arcs.append((lo, hi))
    arcs.sort(); merged = []
    for a in arcs:
        if merged and a[0] <= merged[-1][1]: merged[-1] = (merged[-1][0], max(merged[-1][1], a[1]))
        else: merged.append(a)
    if len(merged) > 1 and merged[0][0] == 0 and merged[-1][1] == 1: merged = [(merged[-1][0], merged[0][1] + 1)] + merged[1:-1]
    return merged
def shape(arcs):
    L = sum(b - a for a, b in arcs)
    if L != H: return 'length %s' % L
    if len(arcs) == 1: return 'semicircle'
    if len(arcs) == 2:
        (a1, b1), (a2, b2) = arcs
        r1, r2 = b1 - a1, b2 - a2; g1 = a2 - b1; g2 = (a1 + 1) - b2
        if (r1, g1) == (r2, g2)[::-1] or (r1 == g2 and r2 == g1): return 'two-arc E_b, b = %s (pattern run %s gap %s run %s gap %s)' % (min(r1, r2), r1, g1, r2, g2)
        if r1 == g1 and r2 == g2: return 'reflected two-arc E_b, b = %s (pattern run %s gap %s run %s gap %s)' % (min(r1, r2), r1, g1, r2, g2)
        return 'two arcs, not of the classified form: run %s gap %s run %s gap %s' % (r1, g1, r2, g2)
    return '%d arcs' % len(arcs)
for k in range(0, 48):
    c = Q(2 * k + 1, 96)
    arcs = section(c)
    print('c = %-6s  arcs %-60s  %s' % (c, ', '.join('[%s, %s)' % (a, b) for a, b in arcs), shape(arcs)))
