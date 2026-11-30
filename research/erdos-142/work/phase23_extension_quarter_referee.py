"""Exact four-point dual against the two-sheet extension in board message 0168."""
from fractions import Fraction as Q

L, h, T, D, H, K = map(Q, ("49/80", "173/560", "11/112", "107/560", "453/1120", "239/2240"))
half = Q(1, 2)
trim = Q(1, 10**7)


def on_odd_sheet(p):
    tag = tuple(int(2*v) for v in p)
    a, b = (1 - (2*v-k) for v, k in zip(p, tag))
    n = L-a-b
    z = D+2*n
    edge = 0 if z<h else max(0, T+z-h)
    assert tag in ((1, 0), (0, 1))
    assert 0<a<1 and 0<b<1 and trim<n<H and n<max(h, h+a-T)
    assert n>=K or n*(L-edge)<(L-a)*z
    return tag, a, b, n


def check():
    points = [(Q(x, 80), Q(y, 800)) for x, y in
              ((19, 769), (39, 569), (59, 369), (79, 169))]
    dual = [0]*4
    gain = 0
    for i, p in enumerate(points):
        tag, a, b, n = on_odd_sheet(p)
        assert a == (Q(21,40) if i%2==0 else Q(1,40)) and n==Q(1,100)
        l, r = (i-1)%4, (i+1)%4
        carry = tuple(points[l][j]+points[r][j]-2*p[j] for j in (0,1))
        assert all(t.denominator==1 for t in carry)
        chord = sum((v-w)**2 for v,w in zip(points[l],points[r]))
        assert chord==half
        dual[l]+=1
        dual[r]+=1
        dual[i]-=2
        gain+=chord
        print(i, tag, 'a,b,n', a,b,n,'carry',*(str(v) for v in carry),'chord',chord)
    assert dual==[0]*4 and gain==2
    print('Unit dual weights. Net height coefficients',dual,'required gain',gain)
    # The partner of every extension base is at (a-1/2,b+1/2) at the
    # same n, which is below h. The physical strip and guard simplify there.
    assert L-half<h<H and 0<D and 0<K and L<1

if __name__=='__main__':
    check()

