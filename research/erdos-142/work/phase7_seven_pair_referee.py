"""Direct coordinate and integer-height verifier for K_7 = 38."""
from itertools import product

Q=7
MASKS=(369458623539343,193009956165376)


def certify(pts):
    left=set(pts)
    layers=[]
    while left:
        free={y for y in left if not any(x!=y and
              ((2*y[0]-x[0])%Q,(2*y[1]-x[1])%Q) in left for x in left)}
        assert free
        layers.append(free)
        left-=free
    h={p:3**(len(layers)-k-1) for k,layer in enumerate(layers) for p in layer}
    for x,y in product(pts,repeat=2):
        z=((2*y[0]-x[0])%Q,(2*y[1]-x[1])%Q)
        if z in pts:
            gap=h[x]+h[z]-2*h[y]
            assert gap>=0 and (x==z or gap>0)
    return max(h.values()),[len(layer) for layer in layers]


if __name__=='__main__':
    sets=[{divmod(i,Q) for i in range(Q*Q) if mask>>i&1} for mask in MASKS]
    assert len(sets[0])==len(sets[1])==19 and sets[0].isdisjoint(sets[1])
    for pts in sets:
        cap,layers=certify(pts)
        print('sites',sorted(pts),'cap',cap,'descending layers',layers)
    print('PASS. Two disjoint 19-point admissible sets, combined size 38.')
