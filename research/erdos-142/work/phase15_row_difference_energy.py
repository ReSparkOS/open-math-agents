"""Count same-row and unrelated-row energies by two independent integer sums."""
from collections import Counter
from fractions import Fraction as F

def check(p, points):
    b = len(points)
    assert all(x == z or (x+z)*pow(2,-1,p)%p not in points for x in points for z in points)
    differences = Counter((x-y)%p for x in points for y in points)
    same = F(p * sum(count**2 for count in differences.values()), b**4)
    orbit = [Counter({a*d%p:n for d,n in differences.items()}) for a in range(1,p)]
    fixed = orbit[0]
    # The double average over all pairs of affine maps reduces to relative slope.
    mixed = F(p * sum(n*row[t] for row in orbit for t,n in fixed.items()), (p-1)*b**4)
    expected = 1 + (F(p,b)-1)**2/(p-1)
    assert mixed == expected
    assert same == F(p*sum((x-y-z+w)%p==0 for x in points for y in points for z in points for w in points),b**4)
    assert same >= F(p,len(differences))
    print("prime",p,"row size",b,"aligned energy",same,"independent energy",mixed)
if __name__ == "__main__":
    check(59, {0,1,3,4,9,10,12,13})
    check(127, {0,1,3,4,9,10,12,13})
    check(509, {sum(e*3**i for i,e in enumerate((n>>j & 1 for j in range(4)))) for n in range(16)})

