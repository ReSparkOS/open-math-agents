"""Verify the bounded-step matching construction on an exact finite torus."""
from collections import Counter
from itertools import product


def main():
    q,N,width=17,16,44
    grid=list(product(range(q),repeat=2))
    steps=range(1,(N+1)//2)
    tile={a for a in grid if all(2*x<q for x in a)}
    height=lambda a:2*sum(x*x for x in a)
    windows=Counter(height(a)//width for a in tile)
    slot=min(windows,key=lambda j:(-windows[j],j))
    window={a for a in tile if height(a)//width==slot}
    ball={a for a in grid if sum(min(t,q-t)**2 for t in a)<2*width}
    bad=lambda b:{d for d in steps if tuple(2*d*x%q for x in b) in ball}
    counts={b:len(bad(b)) for b in grid}
    assert sum(counts.values())==len(steps)*len(ball)
    b=min(grid,key=lambda b:(counts[b],b))
    short=bad(b)
    visits=rows=0
    for x in grid:
        orbit=[tuple((v+n*w)%q for v,w in zip(x,b)) for n in range(N)]
        V={n for n,a in enumerate(orbit) if a in window}
        visits+=len(V)
        for y in V:
            actual={d for d in steps if y-d in V and y+d in V}
            assert actual<=short
            rows+=len(actual)
            for d in actual:
                a,m,c=orbit[y-d],orbit[y],orbit[y+d]
                assert all(u+v==2*w for u,w,v in zip(a,m,c))
                chord=sum((u-v)**2 for u,v in zip(a,c))
                assert chord==height(a)+height(c)-2*height(m)<2*width
    assert visits==N*len(window)
    assert (len(window),len(ball),len(short),b,visits,rows)==(22,257,5,(1,1),352,84)
    print("q",q,"N",N,"tile",len(tile),"window",len(window),"short ball",len(ball))
    print("all slopes: total short steps",sum(counts.values()),"; selected",b,sorted(short))
    print("all 289 offsets: visits",visits,"proper rows",rows,"; all row middles checked")


if __name__=="__main__":
    main()
