"""Exact finite checks for adaptive lattice annuli and cap-mask lifting."""
from collections import Counter,defaultdict
from itertools import product
from fractions import Fraction


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def adaptive():
    m,d,q=7,4,7
    a=(3,2,6,4)
    label=lambda x:dot(x,a)%q
    cube=list(product(range(m+1),repeat=d))
    tilt=lambda g:(2*g-3,-g,4-g,1+g)
    height=lambda x:dot(x,x)+dot(x,tilt(label(x)))
    bands=[(4+3*g,57+6*g) for g in range(q)]
    kept={x for x in cube if bands[label(x)][0]<=height(x)<=bands[label(x)][1]}
    checked=0
    for y in kept:
        b=min(min(v,m-v) for v in y)
        if not b:
            continue
        keys={}
        grad=[2*v+t for v,t in zip(y,tilt(label(y)))]
        for v in product(range(b+1),repeat=d):
            key=(label(v),dot(v,grad))
            if key in keys:
                z=tuple(i-j for i,j in zip(v,keys[key]))
                left=tuple(i-j for i,j in zip(y,z))
                right=tuple(i+j for i,j in zip(y,z))
                assert left!=right and label(left)==label(y)==label(right)
                assert height(left)==height(right)==height(y)+dot(z,z)
                if height(y)+d*b*b<=bands[label(y)][1]:
                    assert left in kept and right in kept
                    checked+=1
                break
            keys[key]=v
    assert checked>0
    print("adaptive lattice fixture:",len(kept),"occupied;",checked,"deep witnesses")

    # Compute synchronous period directions directly. This simple choice of
    # label need not have a particularly short diagonal period at every q.
    u=next((x,y) for b in range(1,q+1) for x,y in product(range(-b,b+1),repeat=2)
           if (x or y) and label((x,y,0,0))==0 and label((0,0,x,y))==0)
    U=u+(0,0)
    V=(0,0)+u
    B=dot(U,U)
    bases={}
    for y in cube:
        base=list(y)
        coords=[]
        for direction in (U,V):
            n=0
            while all(0<=t-h<=m for t,h in zip(base,direction)):
                base=[t-h for t,h in zip(base,direction)]
                n+=1
            coords.append(n)
        base=tuple(base)
        i,j=coords
        assert label(y)==label(base)
        grad=[2*t+s for t,s in zip(base,tilt(label(base)))]
        e,f=dot(grad,U),dot(grad,V)
        rhs=4*B*(height(y)-height(base))+e*e+f*f
        point=(2*B*i+e,2*B*j+f)
        assert dot(point,point)==rhs
        ids=bases.setdefault(base,defaultdict(set))[height(y)]
        assert point not in ids
        ids.add(point)
    assert len(bases)<=sum(map(abs,u))**2*(m+1)**(d-2)
    print("orthogonal congruence grids:",len(bases),"grids; shift",u,"; all",
          len(cube),"two-square identities checked")


def lift():
    # Ternary cap in two dimensions: all four binary vertices, with residue shifts.
    q,m,d=3,11,2
    C=set(product((0,1),repeat=d))
    box=list(product(range(m+1),repeat=d))
    bands=Counter(dot(x,x)//(q*q) for x in box)
    band=bands.most_common(1)[0][0]
    S={x for x in box if dot(x,x)//(q*q)==band}
    counts=[]
    for v in product(range(q),repeat=d):
        A={x for x in S if tuple((a-b)%q for a,b in zip(x,v)) in C}
        counts.append(len(A))
        assert all(tuple(2*a-b for a,b in zip(y,x)) not in A
                   for x in A for y in A if x!=y)
    assert sum(counts)==len(S)*len(C)
    print("cap-mask lifting:",len(S),"sites in the fullest band; expected kept",
          Fraction(len(S)*len(C),q**d),"; best shift",max(counts))


if __name__=="__main__":
    adaptive()
    lift()
    c=Fraction("2.646363597")
    print("interior saving threshold",1-c*c/8)
