"""Verify the reduced determinant in the order-21 rational-grid example."""
from fractions import Fraction
from itertools import product
from phase6_odd_donor import remaining_core


rows={m:(a,b) for m,a,b in remaining_core(Fraction(1,10000))}
assert rows.pop(7)==(5,9)
root=10
others=sorted(set(rows)-{root})
assert len(others)==6
assert all(a!=b and a in rows and b in rows and (a+b-2*m)%21==0
           for m,(a,b) in rows.items())

def reaches_root(f,x):
    for _ in rows:
        if x==root:return True
        x=f[x]
    return False

choices=0
trees=0
for endpoints in product(*(rows[m] for m in others)):
    choices+=1
    arrows=dict(zip(others,endpoints))
    trees+=all(reaches_root(arrows,m) for m in others)
assert (choices,trees)==(64,21)
print('root 10, reduced determinant',trees,'among',choices,'arrow selections')
