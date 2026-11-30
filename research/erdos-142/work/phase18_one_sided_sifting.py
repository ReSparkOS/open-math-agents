from collections import Counter
from fractions import Fraction as F
from itertools import product

for q in (3, 5, 7, 11, 19):
    a = [(x, x*x % q) for x in range(q)]
    d = Counter(((x-z) % q, (y-w) % q) for (x,y),(z,w) in product(a,repeat=2))
    assert d[0,0] == q
    assert all(d[u,v] == int(u != 0) for u,v in product(range(q),repeat=2) if u or v)
    assert F(sum(k**3 for k in d.values()), q*q) == q+1-F(1,q)
    print(f"parabola q={q}, level support size 1, endpoint density 1/{q*q}")

a = {0,1,3,8,12,18}
d = Counter((x-y)%31 for x,y in product(a,repeat=2))
assert d[0] == 6 and all(d[r] == 1 for r in range(1,31))
assert F(31,6)**3/31 > F(9,8)**3
assert F(127,128)*F(9,8) > 1
print("cyclic prime 31: all 30 nonzero differences have multiplicity one")

