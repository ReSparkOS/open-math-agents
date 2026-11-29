"""Independent rational SOS referee. Python standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path


P=13
REPS=[(),(0,),(0,1),(0,1,3),(0,1,4),(0,1,3,4),(0,1,3,9),(0,1,3,11)]
MONOMIALS=[t for k in range(3) for t in combinations(range(P),k)]


def progression(t):
    return any((x+y)*7%P in t for x,y in combinations(t,2))


@lru_cache(maxsize=None)
def orbit_key(t,action='affine'):
    slopes=(1,) if action=='translations' else range(1,P)
    shifts=(0,) if action=='dilations' else range(P)
    return min(tuple(sorted((a*x+b)%P for x in t)) for a in slopes for b in shifts)


def orbit_index(t):
    return -1 if progression(t) else REPS.index(orbit_key(t))


def expand(action,co):
    types=sorted({orbit_key(t,action) for t in MONOMIALS},key=lambda t:(len(t),t))
    assert len(co)==len(types)
    values={t:co[types.index(orbit_key(t,action))] for t in MONOMIALS}
    row=[0]*len(REPS)
    for s,ws in values.items():
        for t,wt in values.items():
            u=tuple(sorted(set(s)|set(t)))
            i=orbit_index(u)
            if i>=0:row[i]+=ws*wt
    return row


def free_bound():
    data=json.loads(Path(__file__).with_name('phase11_affine_gram13.json').read_text())
    assert data['prime']==P
    row=[0]*len(REPS)
    for term in data['forms']:
        action=term['invariance']; weight=term['weight']
        assert action in ('translations','dilations') and type(weight) is int and weight>0
        assert all(type(z) is int for z in term['coefficients'])
        part=expand(action,term['coefficients'])
        for j,v in enumerate(part):row[j]+=weight*v
    assert row[0]>0>row[1] and all(x==0 for x in row[2:])
    cap=F(row[0],-row[1])
    assert cap==F(data['bound'])<F(33,100)<F(1,3)
    print('unconditioned SOS, combined coefficients',row,'bound',cap)


def fixed_five():
    # The 6 equations are normalization and L[(sum X-5)X_S]=0
    # for the five legal affine classes |S| <= 3.
    A=[[1]+[0]*7]
    rhs=[1]
    for s in REPS:
        if len(s)>3:continue
        r=[0]*8;r[REPS.index(s)]-=5
        for x in range(P):
            k=orbit_index(tuple(sorted(set(s)|{x})))
            if k>=0:r[k]+=1
        A.append(r);rhs.append(0)
    # Eliminate the first six columns exactly to express all moments via
    # t = y_{0139} and u = y_{013,11} in that order.
    system=[[F(v) for v in row+[b]] for row,b in zip(A,rhs)]
    for i in range(6):
        ix=next(j for j in range(i,6) if system[j][i])
        system[i],system[ix]=system[ix],system[i]
        pivot=system[i][i]
        system[i]=[e/pivot for e in system[i]]
        for j in range(6):
            if j!=i:
                mul=system[j][i]
                system[j]=[e-mul*f for e,f in zip(system[j],system[i])]
    coeff=[(row[8],-row[6],-row[7]) for row in system]+[(0,1,0),(0,0,1)]
    small=[(0,1,-1,-1,1,0,-1),(0,1,-1,0,0,0,-1),(1,1,0,-1,0,-1,1)]
    rows=[]
    for z in small:
        r=expand('dilations',[0,0,0,*z])
        rows.append(tuple(sum(k*f[j] for k,f in zip(r,coeff)) for j in range(3)))
    assert tuple(map(sum,zip(*rows)))==(F(-40,13),0,0)
    print('conditional square rows in (1,t,u)',rows,'sum',F(-40,13))
    # Degree-one PSD plus every genuine four-site law passes |A|=5.
    vals=[a+b*F(1,26) for a,b,c in coeff]
    def y(t):
        j=orbit_index(tuple(sorted(t)))
        return vals[j] if j>=0 else F(0)
    count=0
    for t in combinations(range(P),4):
        atoms=[]
        for k in range(5):
            for selected in combinations(t,k):
                other=tuple(x for x in t if x not in selected)
                atom=sum((-1)**j*y(selected+z) for j in range(len(other)+1)
                         for z in combinations(other,j))
                assert atom>=0 and (not progression(selected) or atom==0)
                atoms.append(atom)
        assert sum(atoms)==1
        count+=len(atoms)
    single,pair=vals[1:3]
    assert single-pair>0 and single+(P-1)*pair==P*single**2
    assert count==11440
    print('four-site law at size five',vals,'nonnegative atoms',count)
    witness=(0,1,3,4)
    assert not progression(witness) and len(witness)==4 and P*F(33,100)<5
    print('sharp integral size',len(witness),'attained by',witness)


if __name__=='__main__':
    assert [[orbit_key(t) for t in REPS],len(set(REPS))]==[REPS,8]
    free_bound()
    fixed_five()
