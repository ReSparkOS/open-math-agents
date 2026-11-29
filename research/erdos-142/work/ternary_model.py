"""Find small progression-free integer sets which cannot be modeled by cap sets."""
from itertools import combinations, product
from random import Random


def obstruction(A, maxrels=3):
    ids={x:i for i,x in enumerate(A)}
    rects=[(a,b,c,b+c-a) for a,b,c in combinations(A,3) if b+c-a in ids]
    # Fix the first coefficient to one; its nonzero scalar multiples yield the same test.
    for size in range(1, maxrels+1):
        for used in combinations(rects,size):
            for signs in product((1,-1), repeat=size-1):
                coeffs=(1,)+signs
                row={}
                for (a,b,c,d),s in zip(used,coeffs):
                    for x,v in ((a,s),(b,-s),(c,-s),(d,s)):
                        row[x]=(row.get(x,0)+v)%3
                terms=[(x,v) for x,v in row.items() if v]
                if len(terms)==3 and len({v for x,v in terms})==1:
                    vals=sorted({x for rect in used for x in rect})
                    yield vals, sorted(x for x,v in terms), list(zip(used,coeffs))


rng=Random(3142)
record=None
for n in (16,20,26,32,40):
    for _ in range(90):
        order=list(range(n))
        rng.shuffle(order)
        A=set()
        for y in order:
            if not any(2*x-y in A or 2*y-x in A for x in A):
                A.add(y)
        for out in obstruction(sorted(A),3):
            key=(len(out[2]),len(out[0]),max(out[0])-min(out[0]))
            if record is None or key < record:
                record=key
                print(key,out,flush=True)
