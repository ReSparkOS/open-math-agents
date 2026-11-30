"""Independent exhaustive affine-window and fair-per-output-lift checks in prime cycles."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def cap(sites, modulus=None):
    if modulus is None:
        return all((x+z)%2 or (x+z)//2 not in sites for x,z in combinations(sites,2))
    return all(((x+z)*pow(2,-1,modulus))%modulus not in sites for x,z in combinations(sites,2))


def affine_maps(p):
    return product(range(1,p),range(p),range(p))


def lines(T,p):
    """Parallel-line variances, indexed by slope 0,...,p-1 and vertical."""
    result=[]
    for slope in range(p+1):
        bins=Counter(x if slope==p else (y-slope*x)%p for x,y in T)
        result.append(p*sum(t*t for t in bins.values())-len(T)**2)
    assert all(v>=0 for v in result)
    assert sum(result)==len(T)*(p*p-len(T))
    return result


def raw(R,W,p):
    total=squares=0
    for a,u,v in affine_maps(p):
        hits=sum(((a*x+u)%p,(a*y+v)%p) in W for x,y in R)
        total+=hits
        squares+=hits*hits
    mass=p*p*(p-1)
    mu=F(total,mass)
    var=F(squares,mass)-mu*mu
    delta=F(len(R),p*p)
    assert mu==delta*len(W)
    VR,VW=lines(R,p),lines(W,p)
    direct=F(sum(x*y for x,y in zip(VR,VW)),p**4*(p-1))
    assert var==direct
    opt=delta*(1-delta)*max(VW)/(p-1)
    support=max(len({x for x,y in W}), len({y for x,y in W}))
    assert var<=opt<=F(p,p-1)*delta*(1-delta)*len(W)*support
    return mu,var,opt


def window(p, a0,b0,step,iranks,jranks,allowed=None):
    assert step%p and all(0<=i<p for i in (*iranks,*jranks))
    I={a0+step*i for i in iranks}
    J={b0+step*j for j in jranks}
    assert len({x%p for x in I})==len(I) and len({y%p for y in J})==len(J)
    W={(x%p,y%p) for x,y in product(I,J) if allowed is None or x+y in allowed}
    return I,J,W


def raw_fixtures():
    count=attain=0
    for p in (3,5,7):
        plane=set(product(range(p),repeat=2))
        X={x for x in range(p) if x%2==0}
        Y={y for y in range(p) if y!=1}
        Z={z for z in range(p) if z<3}
        cap_role_relation={(x,y) for x,y in product({0,1},{0,1}) if (x+y)%p in {0,1}}
        relations=[set(),plane, {(0,0)}, {(x,x*x%p) for x in range(p)},
                   {(x,y) for x,y in product(X,Y) if (x+y)%p in Z},cap_role_relation,
                   {(x,y) for x,y in plane if (x*x+2*x*y+3*y+1)%p<p//2}]
        windows=[set(),plane,{(1,1)}, {(x,2*x%p) for x in range(p)},
                 window(p,-2,3,2,range(p),range(p-1),{1,3,7})[2],
                 window(p,7,-4,-2,range(p-1),range(p),None)[2],
                 {(x,y) for x,y in plane if (x-y*y)%p<2}]
        for W in windows:
            for R in relations:
                raw(R,W,p)
                count+=1
            # The whole affine line in the maximizing direction attains the
            # exact best variance coefficient for this W, including thin W.
            vs=lines(W,p)
            e=max(range(p+1),key=vs.__getitem__)
            R={(0,x) if e==p else (x,e*x%p) for x in range(p)}
            _,v,bound=raw(R,W,p)
            assert v==bound
            attain+=1
    print(f'Raw moments: {count} relation/window pairs at p=3,5,7; {attain} exact line extremizers.')


def lift_fixture(p,roles,params):
    X,Y,Z=roles
    assert all(cap(T,p) for T in roles)
    a0,b0,step,iranks,jranks,K=params
    I,J,W=window(p,*params)
    inv=pow(step,-1,p)
    N=p*p*(p-1)
    raw_tot=raw_sq=0
    lift_tot=lift_sq=F(0)
    condvar_sum=F(0)
    placements=assignments=both=0
    for lam,u,v in affine_maps(p):
        Xr={(lam*x+u)%p for x in X}
        Yr={(lam*y+v)%p for y in Y}
        Zr=sorted((lam*z+u+v)%p for z in Z)
        XX={x for x in I if x%p in Xr}
        YY={y for y in J if y%p in Yr}
        cand={z:tuple(a0+b0+step*((((z-a0-b0)*inv)%p)+w*p) for w in (0,1)) for z in Zr}
        pred=Counter()
        for x,y in product(XX,YY):
            z=(x+y)%p
            if z in cand and (K is None or x+y in K):
                assert x+y in cand[z]
                pred[(z,cand[z].index(x+y))]+=1
        H=sum(pred.values())
        # Independent raw count in transformed modular source coordinates.
        wr={(x,y) for x,y in W if x in Xr and y in Yr and (x+y)%p in Zr}
        assert len(wr)==H
        nchoices=1<<len(Zr)
        first=second=0
        for bits in product(range(2),repeat=len(Zr)):
            ZZ={cand[z][bit] for z,bit in zip(Zr,bits)}
            if K is not None:
                ZZ.intersection_update(K)
            assert cap(XX) and cap(YY) and cap(ZZ)
            integer_rows={(x,y,x+y) for x,y in product(XX,YY) if x+y in ZZ}
            projected={(x%p,y%p) for x,y,z in integer_rows}
            chosen=dict(zip(Zr,bits))
            selected={(x,y) for x,y in wr
                      if any(a+b==cand[(x+y)%p][chosen[(x+y)%p]] for a in XX for b in YY
                             if a%p==x and b%p==y)}
            assert projected==selected and len(integer_rows)==len(projected)
            count=len(integer_rows)
            assert count==sum(pred[z,bit] for z,bit in chosen.items())
            first+=count
            second+=count*count
        condmu=F(first,nchoices)
        condvar=F(second,nchoices)-condmu**2
        exact=F(sum((pred[z,0]-pred[z,1])**2 for z in Zr),4)
        assert condmu==F(H,2) and condvar==exact
        assert condvar<=F(min(len(I),len(J))*H,4)
        raw_tot+=H
        raw_sq+=H*H
        lift_tot+=condmu
        lift_sq+=F(second,nchoices)
        condvar_sum+=condvar
        both+=any(pred[z,0] and pred[z,1] for z in Zr)
        assignments+=nchoices
        placements+=1
    R={(x,y) for x,y in product(X,Y) if (x+y)%p in Z}
    mu,var,_=raw(R,W,p)
    assert F(raw_tot,N)==mu and F(raw_sq,N)-mu**2==var
    fullvar=lift_sq/N-(lift_tot/N)**2
    assert lift_tot/N==mu/2 and fullvar==var/4+condvar_sum/N
    print(f'p={p}, |W|={len(W)}, |R|={len(R)}, step={step}, |K|={len(K) if K is not None else "all"}: '
          f'{placements} placements, {assignments} lift assignments, {both} two-sided placements; '
          f'raw mean/variance {mu},{var}; lifted mean/variance {mu/2},{fullvar}')


if __name__=='__main__':
    raw_fixtures()
    lift_fixture(5,({0,1},{0,1},{0,1}),(0,0,1,range(5),range(5),None))
    lift_fixture(7,({0,1,3},{0,1,3},{0,1,3}),(7,-4,-2,range(6),range(7),None))
    lift_fixture(7,({0,1,3},{0,1,3},{0,1,3}),(7,-4,-2,range(6),range(7),{3,1,-5,-17}))
