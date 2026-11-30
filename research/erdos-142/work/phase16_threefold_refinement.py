"""Test all coarse optional lifts against a nested three-times-finer grid.

The certificate uses only the four corners of the refined base hull and
one explicitly chosen middle for each coarse tag 11 beyond its cutoff.
"""
from fractions import Fraction as F

def sampled(v, m):
    a,b = v
    return all((2*m*x).denominator == 1 and int(2*m*x)%2 for x in v) and min(v)>0 and F(1,6)<a+b<F(1,2)

def reflected(q,tag,r):
    return tuple(((1-y)-(1-x+i)/2)%1 for x,i,y in zip(q,tag,r))

def lower(p):
    x,y=p
    return 0<x<1 and 0<y<1 and x>F(1,2) and F(2,3)<x+y<F(7,6)

def upper(p):
    x,y=p
    return F(1,2)<x<1 and 0<y<F(1,2) and F(7,6)+F(1,10**6)<x+y<F(5,4)

def check(m):
    assert m%6 == 0 and m>=6
    fine = 3*m
    s=F(1,fine)
    top=(s/2,F(1,6)+s/2)
    bottom=(s/2,F(1,2)-3*s/2)
    for r in (bottom,bottom[::-1]):
        index=int(r[1]>r[0])
        end=list(r)
        end[index]-=2*s
        assert sampled(r,fine) and sampled(end,fine) and upper(reflected(end,(1,0),r))
    assert sampled(top,fine) and sampled(top[::-1],fine)
    left=right=cycles=0
    for i in range(m//2):
        for j in range(m//2):
            q=(F(2*i+1,2*m),F(2*j+1,2*m))
            if not sampled(q,m):
                continue
            a,b=q
            assert sampled(q,fine)
            assert lower(reflected(q,(0,0),top))
            left+=1
            if a<F(1,3):
                assert lower(reflected(q,(1,1),top[::-1]))
                right+=1
            else:
                n=F(1,2)-a-b
                mid=(F(1,2)-2*n-3*s/2,s/2)
                assert sampled(mid,fine)
                assert lower(reflected(q,(1,1),mid))
                assert upper(reflected(mid,(1,0),q))
                cycles+=1
    print("coarse side",m,"fine side",fine,"00 top rows",left,
          "11 top rows",right,"11 two-step cycles",cycles)
if __name__ == "__main__":
    for m in (6,30,42,54,66,90):
        check(m)

