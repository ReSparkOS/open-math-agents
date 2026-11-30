"""Exact finite affine sampling with controlled spacings and weighted row deletions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

def rows(xs):
    site=set(xs)
    return [(a,(a+c)//2,c) for a,c in combinations(sorted(site),2)
            if (a+c)%2==0 and (a+c)//2 in site]

def cap_on_interval(k):
    for size in range(k,0,-1):
        for choice in combinations(range(k),size):
            if not rows(choice): return choice

def audit(xs, weights, steps, k, p):
    assert p>max(xs)-min(xs) and all(p%i for i in range(2,int(p**.5)+1))
    assert all(d%p for d in steps)
    h=p//(4*k)
    assert h
    base=cap_on_interval(k)
    bands={2*h*j+t for j in base for t in range(h)}
    triples=rows(xs)
    outside=[e for e in triples if e[1]-e[0] not in steps]
    mincost=sum(min(weights[i] for i in e) for e in outside)
    gamma=Fraction(len(bands),p)
    good=[a for a in range(p) if all(2*min((a*d)%p,(-a*d)%p)>=h for d in steps)]
    bad_each=1+2*((h-1)//2)
    assert len(good)>=p-len(steps)*bad_each>0
    arctri=(h*h+1)//2
    template_count=sum(all((y+v*d)%p in bands for v in (-1,0,1)) for y in bands for d in range(p))
    assert template_count==len(base)*arctri
    budget=gamma*(sum(weights.values())-Fraction(mincost*arctri,h*len(good)))
    certified=Fraction(0)
    best=0; witness=None
    actual_occ=0
    for a in good:
        for offset in range(p):
            points={x for x in xs if (a*x+offset)%p in bands}
            weight=sum(weights[x] for x in points)
            actual_occ+=weight
            initially_live=[e for e in triples if set(e)<=points]
            assert all(e[1]-e[0] not in steps for e in initially_live)
            # Charging original weights permits deletion of the cheapest still-live row member.
            certified+=weight-sum(min(weights[x] for x in e) for e in initially_live)
            for e in initially_live:
                if all(x in points for x in e):
                    points.remove(min(e,key=lambda x:(weights[x],x)))
            assert not rows(points)
            weight=sum(weights[x] for x in points)
            if weight>best:
                best=weight; witness=tuple(sorted(points))
    count=p*len(good)
    assert Fraction(actual_occ,count)==gamma*sum(weights.values())
    charged=certified/count
    assert best>=charged>=budget
    print("host",len(xs),"weight",sum(weights.values()),"rows",len(triples),"protected",steps,"outsider rows",len(outside))
    print("prime",p,"K",k,"interval cap",base,"band width",h,"ordered template rows",template_count)
    print("good slopes",len(good),"of",p,"finite lower",budget,"exact mean after row charges",charged)
    print("best actual weight",best,"points",witness)

def main():
    a=[x for x in range(63) if x%7 in (0,1,3,5)]
    for special in (False,True):
        weights={x:1+(x%5 if special else 0) for x in a}
        freq=Counter(y-x for x,y,z in rows(a))
        chosen=tuple(v for v,_ in freq.most_common(3)) if special else ()
        audit(a,weights,chosen,5,101)
    a=[x*x for x in range(1,13)]
    audit(a,{x:1 for x in a},(),3,149)
    # Integer arithmetic for the example test thresholds in the note.
    c=Fraction(2646363597,10**9)
    assert 1+c/2<c
    print("illustrative coefficient at u=1, sigma=1/4",1+c/2)
if __name__=="__main__":main()

