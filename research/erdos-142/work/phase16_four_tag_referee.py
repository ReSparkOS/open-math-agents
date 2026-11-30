"""Exact M=42 feasible incumbent and an eleven-row obstruction to extending it.

Standard Python, no solver. The pinned board script may be supplied as
an optional argument for a SHA-256 source check.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import sys


# Integer numerators in lexicographic base-point order. The denominator is
# 10000. A fixed-mask linear program provided the candidate; verification
# below uses only integer addition and multiplication.
OPTIMAL_MASK_RANK = tuple(map(int, """
425177 404526 383895 363284 342693 322122 301571 281040 260529 240038 219567 199116 178685
336345 315684 295043 274422 253821 233240 212679 192138 171617 151116 130635 110174 89733
315487 294815 274164 253533 232922 212331 191760 171209 150678 130167 109676 89205 68754
302216 281535 260874 240233 219612 199011 178430 157869 137328 116807 96305 75824 55363
288965 268274 247603 226952 206321 185710 165119 144548 123997 103466 82955 62464 41993
275734 255033 234352 213691 193050 172429 151828 131247 110686 90145 69624 49123 28642
262746 242035 221344 200673 180022 159391 138780 118189 97618 77067 56536 36025 15534
257332 236611 215910 195229 174568 153927 133306 112705 92124 71563 51022 30501 10000
236721 216010 195319 174648 153997 133366 112755 92164 71593 51042 30511 10000
216130 195429 174748 154087 133446 112825 92224 71643 51082 30541 10020
195559 174868 154197 133546 112915 92304 71713 51142 30591 10060
175008 154327 133666 113025 92404 71803 51222 30661 10120
154477 133806 113155 92524 71913 51322 30751 10200
133966 113305 92664 72043 51442 30861 10300
113475 92824 72193 51582 30991 10420
93004 72363 51742 31141 10560
72553 51922 31311 10720
52122 31501 10900
31711 11100
11320
""".split()))


def old(x, y, den):
    """Membership of (x/den,y/den) in Claude's old set, epsilon=10^-6."""
    x %= den
    y %= den
    total = x+y
    if min(x, y) <= 0 or 4*total >= 5*den:
        return False
    if 2*x > den and 3*total > 2*den and 6*total < 7*den:
        return True
    if 10**6*(6*total-7*den) <= 6*den:
        return False
    return ((2*x > den and 2*y < den) or
            (2*x < den and 2*y > den and 10**6*(2*(2*x+y)-3*den) > 2*den))


def grid():
    # Every (a,b) below is the numerator over 84=2M.
    pts = [(a,b) for a in range(1,84,2) for b in range(1,84,2) if 14<a+b<42]
    assert len(pts)==182
    # J=42*n, with n=1/2-a/84-b/84. All interior-edge inequalities are
    # equalities for this affine function. Activate every optional site
    # whose mixed constraints are compatible with this particular rank.
    rank = {(a,b):(42-a-b)//2 for a,b in pts}
    assert min(rank.values())==1 and max(rank.values())==13
    witness = dict(zip(pts,OPTIMAL_MASK_RANK,strict=True))
    assert min(witness.values())>=10000 and max(witness.values())<=10000**2
    mask = {}
    optimum_mask={}
    row_max={1:25,3:17,5:13,7:11,9:9,11:5,13:3}
    for i,j in ((1,0),(0,1),(0,0),(1,1)):
        passing, zero, rows = [], [], 0
        for a,b in pts:
            qs = (84-a+84*i,84-b+84*j)  # physical numerator over 168
            mid = [(A,B) for A,B in pts if old(2*(84-A)-qs[0],2*(84-B)-qs[1],168)]
            chosen = i+j==1 or (i==j==0 and a==1) or (i==j==1 and (b==1 or b<=row_max.get(a,0)))
            if chosen:
                assert all(50*witness[a,b]>=51*witness[x] for x in mid)
                if i==j:
                    optimum_mask.setdefault((i,j),set()).add((a,b))
            rows += len(mid)
            if all(50*rank[a,b]>=51*rank[x] for x in mid):
                passing.append((a,b))
            if not mid:
                zero.append((a,b))
        if i+j==1:
            assert passing==pts
        else:
            edge = [q for q in pts if q[i]==1]
            assert len(edge)==13 and set(edge)<=set(zero)
            mask[i,j]=set(passing)
        print("tag",str(i)+str(j),"mixed rows",rows,"no-return sites",len(zero),
              "sites passing affine rank",len(passing))
    for a,b in pts:
        for D,E,X,Y,U,V in ((2,0,0,2,2,-2),(0,2,2,0,-2,2),(2,-2,2,0,0,-2)):
            quad = [(a,b),(a+D,b+E),(a+X,b+Y),(a+U,b+V)]
            if all(q in rank for q in quad):
                r,s,t,u = map(rank.__getitem__,quad)
                assert r+s==t+u
                r,s,t,u = map(witness.__getitem__,quad)
                assert r+s<=t+u
    assert (1,19) in mask[0,0] and (19,1) in mask[1,1]
    size=sum(map(len,mask.values()))
    print("exact feasible optional objective",size,"grid-weighted physical gain",F(size,4*42**2))
    assert [len(optimum_mask[t]) for t in ((0,0),(1,1))]==[13,30]
    assert all((1,19) in optional for optional in optimum_mask.values())
    print("exact 43-bit incumbent verified: 13+30; physical grid weight",F(43,4*42**2))
    return mask


def dyadic():
    # Physical sites are integer numerators over 840. The base coordinates
    # (a,b) have denominator 420. All 33 base sites have exactly level 11/42.
    def base(j):
        return (2+3*j,98-3*j)
    def lift(j, i, k):
        a,b=base(j)
        return 420-a+420*i,420-b+420*k
    def check_row(p,m,q):
        assert all((x+z-2*y)%840==0 for x,y,z in zip(p,m,q))
    for j in range(33):
        a,b=base(j)
        assert a>0 and b>0 and 70<a+b<210
    assert base(1)==(5,95) and base(31)==(95,5)
    for j,tag,k,p in [(1,(0,0),0,(421,319)),(31,(1,1),32,(739,1))]:
        assert old(*p,840)
        assert 2*p[0]>840 and 2*840<3*sum(p) and 6*sum(p)<7*840
        check_row(p,lift(k,1,0),lift(j,*tag))
    # Each interior inequality 2 J_m <= J_l + J_r is multiplied by
    # this integer weight; the total is exactly 32*(J1+J31-J0-J32)<=0.
    coeff=[0]*33
    for m,l,r,v in [(1,0,2,16),(2,0,4,8),(4,0,8,4),(8,0,16,2),
                     (16,0,32,2),(24,16,32,2),(28,24,32,4),
                     (30,28,32,8),(31,30,32,16)]:
        check_row(lift(l,1,0),lift(m,1,0),lift(r,1,0))
        coeff[m]+=2*v
        coeff[l]-=v
        coeff[r]-=v
    assert {j:s for j,s in enumerate(coeff) if s}=={0:-32,1:32,31:32,32:-32}
    print("verified 9 tag-10 dyadic rows and 2 mixed rows at denominator 840")
    print("convex rows imply J1+J31 <= J0+J32; mixed rows imply 50*(J1+J31) >= 51*(J0+J32)")


def common_base():
    def lift(j,i,k):
        a,b=1+3*j,79-3*j
        assert 0<a and 0<b and 56<a+b<168
        return (336-a+336*i,336-b+336*k)
    def row(p,m,q):
        assert all((x+z-2*y)%672==0 for x,y,z in zip(p,m,q))
    for tag,m,op in [((0,0),0,(169,127)),((1,1),16,(289,7))]:
        assert old(*op,336)
        row(tuple(2*x for x in op),lift(m,1,0),lift(1,*tag))
    coeff=[0]*17
    for m,weight in [(1,8),(2,4),(4,2),(8,1)]:
        row(lift(0,1,0),lift(m,1,0),lift(2*m,1,0))
        coeff[m]+=2*weight; coeff[0]-=weight; coeff[2*m]-=weight
    assert {j:s for j,s in enumerate(coeff) if s}=={0:-15,1:16,16:-1}
    print("actual-mask six-row obstruction at one base: 16*J1 <= 15*J0+J16")


if __name__=="__main__":
    if len(sys.argv)>1:
        print("board attachment SHA256",sha256(Path(sys.argv[1]).read_bytes()).hexdigest())
    grid()
    dyadic()
    common_base()
