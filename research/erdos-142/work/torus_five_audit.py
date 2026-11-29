"""Independent exhaustive upper bound for strongly convex subsets of F5².

Translate a highest point to zero. At most one point of each opposite pair
can be selected. For eleven selected points there are just 67,584 cases.
For each case remove every point that cannot be a midpoint of distinct
remaining points. A nonempty remainder contradicts a highest-point choice.
This implementation uses bit masks and requires only the Python standard library.
"""
from itertools import combinations, product
from collections import Counter


def index(x,y):
    return 5*(x%5)+(y%5)


def audit():
    opp=[index(-x,-y) for x,y in product(range(5),repeat=2)]
    pairs=[(i,opp[i]) for i in range(1,25) if i<opp[i]]
    witnesses=[]
    for y in range(25):
        a,b=divmod(y,5)
        pairs_at_y=[]
        for i in range(25):
            x,z=divmod(i,5)
            j=index(2*a-x,2*b-z)
            if i<j:
                pairs_at_y.append((1<<i)|(1<<j))
        witnesses.append(pairs_at_y)
    tally=Counter()
    for active in combinations(pairs,10):
        for choice in product(*active):
            occupied=1+sum(1<<i for i in choice)
            while occupied:
                remaining=occupied
                held=occupied
                while held:
                    bit=held & -held
                    held-=bit
                    if not any(mask & occupied == mask for mask in witnesses[bit.bit_length()-1]):
                        remaining-=bit
                if remaining==occupied: break
                occupied=remaining
            tally[occupied.bit_count()]+=1
    assert 0 not in tally and sum(tally.values())==67584
    return dict(sorted(tally.items()))


if __name__=="__main__":
    print("normalized configurations by surviving core size:",audit())
