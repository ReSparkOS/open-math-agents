"""Exhaustive independent audit for the normalized seven-by-seven torus sections.

Take 0 as highest, (1,0) as the next highest, and (0,1) as the highest
selected point outside their line. This is possible by translation and an
invertible linear change. Every selected pair outside the line must avoid
having any of those three points as midpoint, unless the endpoints coincide.
"""
from itertools import combinations
from collections import Counter


def audit(p=7,target=20):
    n=p*p
    points=[divmod(i,p) for i in range(n)]
    def reflected(i,j):
        a,b=points[i]
        x,y=points[j]
        return p*((2*a-x)%p)+(2*b-y)%p
    lines={i:[] for i in range(n)}
    for y in range(n):
        lines[y]=[(1<<x)|(1<<reflected(y,x)) for x in range(n) if x<reflected(y,x)]
    def has_witness(y,mask):
        return any(mask&e==e for e in lines[y])
    axis=[i for i,(a,b) in enumerate(points) if b==0]
    outside=sum(1<<i for i,(a,b) in enumerate(points) if b!=0)
    links=[]
    for x in range(n):
        others={reflected(y,x) for y in (0,p,1)}-{x}
        links.append(sum(1<<i for i in others))
    def independent(avail,chosen,need):
        if need==0:
            yield chosen
            return
        while avail.bit_count()>=need:
            bit=avail & -avail
            avail-=bit
            i=bit.bit_length()-1
            yield from independent(avail & ~links[i],chosen|bit,need-1)
    def core(mask):
        while mask:
            held=mask
            after=mask
            while held:
                bit=held & -held
                held-=bit
                if not has_witness(bit.bit_length()-1,mask):
                    after-=bit
            if after==mask:
                return mask
            mask=after
        return mask
    tally=Counter()
    for size in range(2,(p+1)//2+1):
        axial=[]
        for t in combinations(axis[2:],size-2):
            mask=(1<<0)|(1<<p)|sum(1<<i for i in t)
            if not has_witness(0,mask) and not has_witness(p,mask-1):
                axial.append(mask)
        avail=outside & ~(1<<1) & ~links[1]
        for other in independent(avail,1<<1,target-size-1):
            for a in axial:
                s=a|other
                c=core(s)
                if not c:
                    raise ValueError(("valid counterexample",p,target,[points[i] for i in range(n) if s>>i&1]))
                tally[c.bit_count()]+=1
    return dict(sorted(tally.items()))


if __name__=="__main__":
    print(audit(),flush=True)
