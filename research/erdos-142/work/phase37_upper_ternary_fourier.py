"""Exact finite Fourier tests, storing a+b*omega as the integer pair (a,b)."""
from collections import Counter
from itertools import combinations
from math import comb

from phase37_upper_ternary_shifts import make_tables


UNITS=((1,0),(0,1),(-1,-1))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%3


def transform(vectors,table):
    result=[]
    for chi in vectors:
        a=b=0
        for t,f in zip(vectors,table):
            if f:
                r,s=UNITS[-dot(t,chi)%3]
                a+=r*f
                b+=s*f
        result.append((a,b))
    return result


def carryless_alignment(vectors,lines):
    count=len(vectors)
    k=len(vectors[0])
    F=[0]*count
    P=[0]*count
    formula=[[0,0] for _ in vectors]
    for a,c,_ in lines:
        base=vectors[a]
        direction=tuple((j-i)%3 for i,j in zip(base,vectors[c]))
        I=[i for i,d in enumerate(direction) if d]
        preferred={i:((1-base[i])*direction[i])%3 for i in I}
        pair=next((i,j) for i,j in combinations(I,2) if preferred[i]!=preferred[j])
        for t_index,t in enumerate(vectors):
            index={i:(preferred[i]-t[i]*direction[i])%3 for i in I}
            F[t_index]+=len(set(index.values()))==1
            P[t_index]+=index[pair[0]]==index[pair[1]]
        for chi_index,chi in enumerate(vectors):
            if all(not chi[i] or i in I for i in range(k)) and not dot(chi,direction):
                angle=sum(-chi[i]*(1-base[i]) for i in I)%3
                r,s=UNITS[angle]
                factor=3**(k-len(I)+1)
                formula[chi_index][0]+=r*factor
                formula[chi_index][1]+=s*factor
    exact=transform(vectors,F)
    assert exact==list(map(tuple,formula))
    assert F[0]==P[0]==0 and all(f<=p for f,p in zip(F,P))
    assert exact[0]==(sum(F),0)
    assert all(x==(0,0) for chi,x in zip(vectors,exact) if sum(bool(v) for v in chi)==1)
    real2=lambda z:2*z[0]-z[1]
    assert (count-1-2*k)*min(map(real2,exact))<=-2*sum(F)
    exactP=transform(vectors,P)
    assert all(z==(0,0) for chi,z in zip(vectors[1:],exactP[1:])
               if sum(bool(v) for v in chi)!=2)
    assert 12*comb(k,2)*min(map(real2,exactP))<=-2*count*len(lines)
    return F,P


def integer_rows(sites):
    return sum((a+b)%2==0 and (a+b)//2 in sites for a,b in combinations(sites,2))


def small():
    sites={0,2,3,7,8,10,15,19,21,24,26}
    vs,plus,_,third=make_tables(3)
    unused=sites.copy()
    lines=[]
    for a,b in combinations(sorted(sites),2):
        c=third[a][b]
        if {a,b,c}<=unused:
            lines.append((a,b,c))
            unused-={a,b,c}
    F,P=carryless_alignment(vs,lines)
    assert all(f<=integer_rows({plus[t][a] for a in sites}) for t,f in enumerate(F))
    print("11-point ordinary cap, maximal disjoint lines",lines,
          "full-alignment table histogram",sorted(Counter(F).items()),
          "pair-test histogram",sorted(Counter(P).items()))


def packet(k,mode):
    vs,plus,neg,_=make_tables(k)
    N=len(vs)
    by={v:i for i,v in enumerate(vs)}
    one=by[(1,)*k]
    H=[0,one,neg[one]]
    chi=(1,)*(k-2)+(2,2) if k%3==1 else (1,)*(k-1)+(2,)
    if k%3==0:
        chi=(1,)*k
    assert all(chi) and not sum(chi)%3
    wanted={t for t,v in enumerate(vs)
            if (dot(v,chi)==1 if mode=='one' else t not in H)}
    cosets={}
    for t in sorted(wanted):
        line=tuple(sorted(plus[t][h] for h in H))
        if line not in cosets:
            phase=plus[one][neg[t]]
            cosets[line]=[plus[phase][h] for h in H]
    raw=list(cosets.values())
    for t in range(N):
        # A binary counter read in ternary gives distinct AP-free high tags.
        packet_sites=set()
        for i,line in enumerate(raw):
            label=sum(int(digit)*3**j for j,digit in enumerate(reversed(bin(i)[2:])))
            for u in line:
                packet_sites.add(label*(3*N)+plus[t][u])
        assert integer_rows(packet_sites)==(t in wanted)
    exact=transform(vs,[int(t in wanted) for t in range(N)])
    nonzero=[v for v,z in zip(vs[1:],exact[1:]) if z!=(0,0)]
    if mode=='one':
        assert len(nonzero)==2 and all(all(v) for v in nonzero)
    else:
        assert len(nonzero)==N//3-1
        assert set(z for z in exact[1:] if z!=(0,0))=={(-3,0)}
    print(k,"digits, model",mode,"integer sites",3*len(raw),"positive shifts",len(wanted),
          "nonzero nonconstant modes",len(nonzero),"weights",sorted({sum(bool(j) for j in v) for v in nonzero}))


if __name__=='__main__':
    small()
    for depth in (3,4):
        for model in ('one','complement'):
            packet(depth,model)
