"""Exact local replacements and optional exhaustive maxima on 2 through 41 sites."""
from itertools import combinations,product


def verify_cap(values,endpoint):
    assert values==sorted(set(values)) and 0<=min(values)<=max(values)<=endpoint
    assert not any(x+z==2*y for x,z in combinations(values,2) for y in values)


def improvement_exists(n,goal):
    """Enumerate caps increasingly; adding y forbids all 2y-x for earlier x."""
    def visit(chosen,available):
        need=goal-len(chosen)
        if need<=0: return chosen
        while available.bit_count()>=need:
            bit=available&-available
            y=bit.bit_length()-1
            available-=bit
            child=available
            for x in chosen:
                child &= ~(1 << (2*y-x))
            ans=visit(chosen+(y,),child)
            if ans is not None:return ans
        return None
    return visit((),(1<<n)-1)


if __name__=='__main__':
    tiles={5:[0,1,3,7,8,10,18,21,22,25,27,30,31],4:[0,1,5,6,8,13,14,17,19]}
    for b,cap in tiles.items():
        shifts=(1,b,b*b)
        width=sum(shifts)
        discrepancy={sum(d*v for d,v in zip(shifts,digits)) for digits in product(range(-2,3),repeat=3)}
        assert discrepancy==set(range(-2*width,2*width+1))
        verify_cap(cap,width)
        assert improvement_exists(width+1,len(cap)+1) is None
        print("shifts",shifts,"width",width,"discrepancies",min(discrepancy),max(discrepancy),
              "exact replacement maximum",len(cap),"list",cap)
    for s in range(1,5):
        cap=sorted(sum(3**j*v for j,v in enumerate(digits)) for digits in product(range(2),repeat=s))
        width=(3**s-1)//2
        verify_cap(cap,width)
        assert improvement_exists(width+1,2**s+1) is None
        print("ternary shifts length",s,"sites",width+1,"exact maximum",2**s)
