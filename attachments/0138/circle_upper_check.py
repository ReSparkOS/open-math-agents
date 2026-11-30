"""Sanity test of the upper inequality N*mu - P_N*Lambda(U) <= r3(N) on random and hill-climbed unions of grid cells
(exact Lambda via the piecewise-linear trapezoid rule, as in circle_witness_check.py)."""
import random, sys
from fractions import Fraction as F
sys.path.insert(0, sys.argv[1])
from circle_witness_check_lib import Lam, max_cap
random.seed(7)
for Nn in (5, 8, 11):
    r = len(max_cap(Nn)); P = ((Nn - 1) ** 2) // 4
    for Mgrid in (8, 12):
        best = F(-10**9)
        for trial in range(60):
            cells = [i for i in range(Mgrid) if random.random() < random.choice([0.2, 0.35, 0.5])]
            # small hill climb on cell membership
            def val(cs):
                iv = [(F(i, Mgrid), F(i + 1, Mgrid)) for i in cs]
                return Nn * F(len(cs), Mgrid) - P * Lam(iv, Mgrid)
            cur = set(cells); v = val(sorted(cur))
            for _ in range(25):
                i = random.randrange(Mgrid); nxt = set(cur) ^ {i}
                w = val(sorted(nxt))
                if w > v: cur, v = nxt, w
            best = max(best, v)
        print(f"N={Nn} r3={r} grid={Mgrid}: best N*mu-P*Lambda found = {float(best):.4f}  (<= r3? {best <= r})")
