"""Exhaust integer, unbounded-height unit masks. No solver or external packages."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


WITNESSES = {
    8: (0,0,1,3,6,10,15,21),
    10: (0,0,1,3,1,0,0,3,0,-2),
    12: (0,0,1,19,22,26,39,45,52,60,69,79),
}


def bezout(a,b):
    """Return g>0 and u,v such that ua+vb=g."""
    s,t=abs(a),abs(b)
    u,v,U,V=1,0,0,1
    while t:
        q,s,t=s//t,t,s%t
        u,U=U,u-q*U
        v,V=V,v-q*V
    u=u if a>=0 else -u
    v=v if b>=0 else -v
    assert s==u*a+v*b and s>0
    return s,u,v


def obstruction(candidates,original):
    # Each row is an integer affine function [constant, free-variable coefficients].
    rows=[list(row) for row in original]
    pending=list(candidates)
    while pending:
        if any(not any(row) for row in rows):
            return "forced zero"
        # Deal with fixed rows and small pivots first, for speed only.
        choice=min(pending,key=lambda i:min((abs(c) for c in rows[i][1:] if c),default=0))
        pending.remove(choice)
        eq=rows[choice]
        cols=[j for j in range(1,len(eq)) if eq[j]]
        if not cols:
            if eq[0]!=1:
                return "inconsistent unit"
            continue
        pivot=min(cols,key=lambda j:abs(eq[j]))
        for j in cols:
            a,b=eq[pivot],eq[j]
            if b%a==0:
                continue
            g,u,v=bezout(a,b)
            # Unimodular column change, determinant (ua+vb)/g=1.
            for row in rows:
                x,y=row[pivot],row[j]
                row[pivot]=u*x+v*y
                row[j]=(-b//g)*x+(a//g)*y
        a=eq[pivot]
        rhs=1-eq[0]
        assert all(c%a==0 for c in eq[1:])
        if rhs%a:
            return "integer divisibility"
        # Pivot is an unrestricted integer function of all remaining free variables.
        coeffs=[-c//a for c in eq[1:]]
        const=rhs//a
        for row in rows:
            factor=row[pivot]
            row[0]+=factor*const
            if factor:
                for j,c in enumerate(coeffs,1):
                    row[j]+=factor*c
            del row[pivot]
    if any(not any(row) for row in rows):
        return "forced zero"
    raise AssertionError(f'feasible mask {candidates}')


def bits(mask):
    while mask:
        low=mask&-mask
        yield low.bit_length()-1
        mask^=low


def target_masks(n,geometric,t):
    # An integer linear shear and a constant normalize f(0)=f(1)=0.
    low=[(0,0)+tuple((m>>j)&1 for j in range(n-2))
         for m in range(1<<(n-2))]
    odd=[sum(((v[x]^v[z])<<i) for i,(x,y,z) in enumerate(geometric)) for v in low]
    masks=set()
    survivors=0
    for v,possible in zip(low,odd):
        if possible.bit_count()<t:
            continue
        # A height v+2w has second difference Dv+2Dw; on odd rows its
        # second bit must vanish for an exact unit.
        bit1=sum(((((v[x]+v[z]-2*v[y])>>1)&1)<<i)
                 for i,(x,y,z) in enumerate(geometric))
        for high_odd in odd:
            hit=possible & ~(bit1^high_odd)
            if hit.bit_count()>=t:
                survivors+=1
                masks.add(hit)
    exact=set()
    for mask in masks:
        exact.update(combinations(bits(mask),t))
    return survivors,len(masks),exact


def certify(n,show=True):
    f=WITNESSES[n]
    geometric=[(x,(x+z)//2,z) for x in range(n) for z in range(x+2,n,2)]
    values=[f[x]+f[z]-2*f[y] for x,y,z in geometric]
    assert 0 not in values
    target=values.count(1)+1
    assert target=={8:7,10:10,12:14}[n]
    forms=[(0,*(int(j==x)-2*int(j==y)+int(j==z) for j in range(2,n)))
           for x,y,z in geometric]
    survivors,patterns,masks=target_masks(n,geometric,target)
    reasons=Counter(obstruction(mask,forms) for mask in masks)
    if show:
        print(f'n={n} all {4**(n-2)} normalized mod-4 assignments: {survivors} survive, '
              f'{patterns} distinct candidate patterns, {len(masks)} target subsets. '
              f'Obstructions={dict(sorted(reasons.items()))}; K_Z({n})={target-1}.',flush=True)


def eight_site_rational_check():
    n = 8
    witness = [Fraction(x, 2) for x in (0, 0, -2, -2, -3, -2, -2, 0)]
    triples = [(x, (x+z)//2, z) for x in range(n) for z in range(x+2,n,2)]
    values = [witness[x] + witness[z] - 2*witness[y] for x,y,z in triples]
    assert values.count(1) == 7 and 0 not in values
    forms = [[0, *(int(x==i)+int(z==i)-2*int(y==i) for i in range(2,n))]
             for x,y,z in triples]
    cases = 0
    for subset in combinations(range(len(forms)), 8):
        rows = [row[:] for row in forms]
        for selected in subset:
            eq = rows[selected]
            pivot = next((j for j in range(1,len(eq)) if eq[j]), None)
            if pivot is None:
                if eq[0] != 1:
                    break
                continue
            coeff = eq[pivot]
            substitution = [Fraction(1-eq[0], coeff)]
            substitution.extend(Fraction(-v, coeff) for v in eq[1:])
            for row in rows:
                multiple = row[pivot]
                row[:] = [a + multiple*b for a,b in zip(row, substitution)]
                del row[pivot]
        else:
            assert any(not any(row) for row in rows)
        cases += 1
    print(f'All {cases} target subsets excluded over the rationals; K_Q(8)=7.')


if __name__=='__main__':
    for n in WITNESSES:
        certify(n)
    eight_site_rational_check()
