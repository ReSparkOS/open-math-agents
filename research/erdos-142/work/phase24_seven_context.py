"""Check joint replacements across full and seven-site cubes, plus the local face charge.
Run python work/phase24_seven_context.py. It reuses the standard-library face census.
"""
from itertools import combinations, product
from phase24_sharp_face_discharge import check
from phase24_face_discharge import TYPES

Q={0,1,5,6,25,26,30,31}
V={0,1,3,7,8,10,18,21,22,25,27,30,31}
OLD=[Q]+[Q-{q} for q in sorted(Q)]
NEW=[V]+[{25,27,31} if q<25 else {0,2,6} for q in sorted(Q)]

def cap(s):
    return not any(2*y-x in s for x,y in combinations(sorted(s),2))
def residual(a,b,c):
    return {x+z-2*y for x,y,z in product(a,b,c)}

def main():
    assert list(map(len,NEW))==[13]+[3]*8
    for a,b in zip(OLD,NEW):
        assert cap(b) and min(a)<=min(b)<=max(b)<=max(a)
    for i,j,k in product(range(9),repeat=3):
        assert residual(NEW[i],NEW[j],NEW[k])<=residual(OLD[i],OLD[j],OLD[k])
    intersection_tests=0
    for a,b in product(OLD,repeat=2):
        for delta in {x-y for x,y in product(a,b)}-{0}:
            assert not cap(a|{delta+y for y in b})
            intersection_tests+=1
    assert intersection_tests>0
    print("All 729 ordered mixed midpoint discrepancy containments passed.")
    print("Overlapping source pairs at distinct centers ruled out:",intersection_tests)
    edge={(1,4):4,(1,5):10,(2,4):2,(2,5):6,(5,6):2,(6,7):-2}
    def outgoing(t,n):
        return edge.get((t,n),0) if t<n else -edge.get((n,t),0)
    minima={}
    for t,neighbors,face_lows in check():
        d=TYPES[t][0]
        balance=12*(3-d)-sum(outgoing(t,n) for n in neighbors)
        for low in face_lows:
            weight={1:2,2:3,3:2}.get(low,0)
            balance-=weight*((4-low) if d==2 else -low)
        minima[t]=min(minima.get(t,999),balance)
    assert all(x>=6 for t,x in minima.items() if t!=7)
    assert minima[7]>=-5
    print("Minimum balances, types 0 through 7:",*[minima[t] for t in range(8)])
    # D >= m/2 - (11/12)*M; 11/12 < 12/13.
    assert 11*13<12*12
if __name__=='__main__': main()
