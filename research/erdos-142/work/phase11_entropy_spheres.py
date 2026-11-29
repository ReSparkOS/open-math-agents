"""Exact total variation of digit marginals for spherical progression-free sets."""
from collections import Counter
from fractions import Fraction as F

def distributions(m,d):
    rows=[Counter({0:1})]
    for j in range(d):
        new=Counter()
        for s,n in rows[-1].items():
            for x in range(m):
                new[s+x*x]+=n
        rows.append(new)
    return rows

def check(m,d,t):
    rows=distributions(m,d)
    collision=sum(count**2 for count in rows[2].values())
    # Independent direct equality count.
    stop=m-1
    direct=m*m
    for u in range(1,stop+1):
        for v in range(1,stop+1):
            direct+=2*sum(1 for c in range(m-u) for b in range(m-v)
                          if u*(2*c+u)==v*(2*b+v))
    assert collision==direct
    def tv(r):
        mass=rows[d][r]
        numerator=sum(count*abs(m**t*rows[d-t].get(r-s,0)-mass)
                      for s,count in rows[t].items())
        return F(numerator,2*m**t*mass)
    candidate=min((tv(r),r,mass) for r,mass in rows[d].items() if 4*d*m*m*mass>=m**d)
    distance,radius,card=candidate
    print('d,m,t',d,m,t,'radius squared',radius,'shell size',card,
          'total variation',distance,'(~',float(distance),')')

if __name__=='__main__':
    assert __debug__
    check(8,10,2)
    check(8,32,2)
