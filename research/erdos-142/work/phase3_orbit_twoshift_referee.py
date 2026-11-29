"""Independent verifier for two different translations, one per window.

Group shifts by their full list of changed ordinary coordinate pairs on every
grid, including both limiting-area measurements. The computation does not
assume that equivalence at grid 12 implies equivalence on finer grids.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from phase3_orbit_splice_referee import variations,feasible


def main():
    eps=F(1,10000)
    params=[(12,F(0)),(12,F(1,36)),(12,eps),(24,eps),(36,eps)]
    alternatives=[variations(*p)[0] for p in params]
    changes=[Counter() for _ in range(36)]
    for dx,dy in product(range(12),repeat=2):
        if dx==dy==0:continue
        images=[fn(dx,dy) for fn in alternatives]
        for j in range(36):
            key=tuple(tuple(z[j] for _,_,z in img) for img in images)
            changes[j][key]+=1
    null,cut,*tests=images
    def area_delta(original,modification):
        return sum(w*(len(S^f)-len(S)) for (w,S,_),f in zip(original,modification))/144
    for i,group in enumerate(changes):
        changes[i]=[(signature[2:],mult,area_delta(null,signature[0]),area_delta(cut,signature[1]))
                    for signature,mult in group.items()]
    late_base=sum(w*len(S) for w,S,_ in cut)/144
    maximum=F(0)
    cnt=Counter()
    for i,j in combinations(range(36),2):
        for (edges,a,x,r),(other,b,y,s) in product(changes[i],changes[j]):
            cnt['all']+=a*b
            if x+y<=0:continue
            cnt['positive']+=a*b
            for (q,_),template,fx,fy in zip(params[2:],tests,edges,other):
                if any(not feasible(q,S^f^g) for (_,S,_),f,g in zip(template,fx,fy)):
                    break
                cnt[q]+=a*b
                if q==12:maximum=max(maximum,late_base+r+s)
    assert [cnt[x] for x in ('all','positive',12,24,36)]==[12882870,3814436,102772,6301,0]
    assert maximum==F(1505,5184)
    print('Independent PASS',dict(cnt),'cutoff maximum',maximum)


if __name__=='__main__':
    main()
