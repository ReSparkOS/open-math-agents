"""Localized occupied-overlap experiment in Z/5003Z, using exact integers only."""
from collections import Counter
from fractions import Fraction as Q
from math import comb,ceil
from phase21_one_and_two_frequencies import A,P

def bitmask(s):
    return sum(1<<i for i in s)
U=(1<<P)-1
def rotate(t,k):
    return ((t<<k)&U)|(t>>(P-k))
def window(freqs):
    return bitmask(i for i in range(P) if all(min((i*f)%P,(-i*f)%P)<=r for f,r in freqs))

def trials(parent,cap,model):
    w=window(model)
    pairs=Counter()
    for x in range(P):
        box=rotate(w,x)
        if box & ~parent==0:
            pairs[(box&cap).bit_count()]+=1
    n=w.bit_count(); I=parent.bit_count()
    target=ceil(Q(3*(parent&cap).bit_count()*n,2*I))
    sizes=sorted(pairs)
    def stats(k):
        wsum=sum(v*comb(a,k) for a,v in pairs.items())
        if not wsum: return None
        return (Q(sum(a*v*comb(a,k) for a,v in pairs.items()),wsum),
                Q(sum(v*comb(a,k) for a,v in pairs.items() if a>=target),wsum))
    order=next((k for k in range(max(sizes)+1) if stats(k)[0]>target-1),None)
    # Sanity check the two-sample size bias directly through distinct pairs.
    centers=[x for x in range(P) if rotate(w,x)&~parent==0]
    feasible_mask=bitmask(centers)
    shifted=[rotate(w,x)&feasible_mask for x in A if (parent>>x)&1]
    direct=sum((u&v).bit_count() for i,u in enumerate(shifted) for v in shifted[i+1:])
    assert direct==sum(v*comb(a,2) for a,v in pairs.items())
    print("radii",model,"size",n,"candidate centers",sum(pairs.values()),"target count",target,
          "maximum",max(sizes),"first certifying order",order)
    for k in (0,1,2,4,8,order):
        if k is not None:
            mean,prob=stats(k)
            print(k,"weighted mean",str(mean),"success proportion",str(prob))
    return order,max(sizes)

if __name__=="__main__":
    cap=bitmask(A)
    assert all((2*x-y)%P not in A for x in A for y in A if x!=y)
    par=rotate(window([(63,1450),(159,1450)]),8)
    for parent,fs in [(U,[(63,1450),(159,1450)]),
                      (par,[(63,1204),(159,1204),(1362,1204)]),
                      (par,[(63,503),(159,1436)])]:
        trials(parent,cap,fs)
