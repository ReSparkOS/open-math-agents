"""Exact carry transition maxima, using all maximal cap subsets of the digit alphabet."""
from itertools import combinations, product
from math import log


def cap(points):
    bag=set(points)
    return all((x+z)%2 or (x+z)//2 not in bag for x,z in combinations(bag,2))


def maximal(q):
    all_caps=[]
    for mask in range(1<<q):
        sites=[x for x in range(q) if (mask>>x)&1]
        if cap(sites):
            all_caps.append((mask,sites))
    masks={m for m,_ in all_caps}
    return [s for m,s in all_caps if all((m|(1<<x)) not in masks for x in range(q) if not (m>>x)&1)]


def matrix(q):
    caps=maximal(q)
    best=[0,0]
    witnesses=[None,None]
    for i,first in enumerate(caps):
        for second in caps[i:]:
            hull=[0]*(2*q)
            for x,y in product(first,second):
                hull[x+y]+=1
            for third in caps:
                for out in (0,1):
                    score=sum(hull[z+q*out] for z in third)
                    if score>best[out]:
                        best[out]=score
                        witnesses[out]=(first,second,third)
    return best,witnesses


if __name__=="__main__":
    for q in range(2,13):
        (a,b),witnesses=matrix(q)
        print(f"base={q} no-carry={a} carry={b} row-sum={a+b} ambient={q*q} cost_per_natural_log={log(q*q/(a+b))/log(q):.6f}")
        if q in (3,4):
            print("  maximizing digit sets:",witnesses)

