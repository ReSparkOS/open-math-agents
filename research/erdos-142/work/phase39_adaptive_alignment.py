"""Exhaust the three-digit integer caps and allow every digit block."""
from collections import Counter
from itertools import combinations
from phase37_upper_ternary_shifts import make_tables

N=27
words,add,neg,third=make_tables(3)
def dot(x,y):
    return sum(a*b for a,b in zip(words[x],words[y]))%3
def mask(x):
    return sum(int(bool(d))<<j for j,d in enumerate(words[x]))
def smask(triple):
    a,b,_=triple
    return sum(int(x!=y)<<j for j,(x,y) in enumerate(zip(words[a],words[b])))
lines=[(a,b,third[a][b]) for a,b in combinations(range(N),2) if b<third[a][b]]
def mean_coefficients(line):
    u,v,w=line
    counts=[0]*N
    for t in range(N):
        a,b,c=(add[t][i] for i in line)
        counts[t]=int(a+c==2*b or a+b==2*c or b+c==2*a)
    return [sum(v*(2 if not dot(f,t) else -1) for t,v in enumerate(counts)) for f in range(N)]
masks=[sum(1<<j for j in l) for l in lines]
support=list(map(smask,lines))
coef=list(map(mean_coefficients,lines))
chars={J:[i for i in range(1,N) if i<neg[i] and mask(i)&J==mask(i) and mask(i).bit_count()>=2]
       for J in (3,5,6,7)}
site=[[sum(1<<j for j in range(N) if dot(i,j)==k) for k in range(3)] for i in range(N)]
def check(A):
    plus=[i for i,v in enumerate(masks) if A&v==v]
    gains=[]
    active=0
    for J,I in chars.items():
        included=[i for i in plus if support[i]&J==support[i]]
        if not included:continue
        active+=1
        coeff=[sum(coef[i][u] for i in included) for u in I]
        low=min(coeff)
        assert low<0
        gains.extend(max((A&h).bit_count() for h in site[i]) for i,c in zip(I,coeff) if c==low)
    return active,max(gains,default=0)
def enumerate_caps(xs,av,emit):
    if xs.bit_count()+av.bit_count()<9:return
    if xs.bit_count()>=9:emit(xs)
    while av:
        low=av&-av
        x=low.bit_length()-1
        av^=low
        remain=av
        members=xs
        while members:
            bit=members&-members
            y=bit.bit_length()-1
            members^=bit
            for z in (2*x-y,2*y-x,(x+y)//2 if (x+y)%2==0 else -1):
                if 0<=z<N:remain &= ~(1<<z)
        enumerate_caps(xs|low,remain,emit)
def main():
    table=Counter();witnesses={}
    def emit(A):
        active,best=check(A)
        key=(A.bit_count(),bool(active),best)
        table[key]+=1
        if key not in witnesses:witnesses[key]=[j for j in range(N) if A>>j&1]
    enumerate_caps(0,(1<<N)-1,emit)
    print('size, has a digit block with a line, highest selected class count, number of sets')
    for key,val in sorted(table.items()):print(key,val)
    print('balanced despite some signal:',[(witnesses[key],table[key]) for key in sorted(table)
          if key[1] and key[0]==3*key[2]])
if __name__=='__main__':main()

