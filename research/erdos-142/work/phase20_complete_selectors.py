"""Exact circle counts for complete selectors and the carry-separated cap coloring."""
from fractions import Fraction
from itertools import product


def raw_count(period, cells):
    return sum(((a+c+e*period+d)//2) % period in cells
               for a in cells for c in cells for e,d in product(range(2), repeat=2))


def kernel_test(period,cells):
    """Decide improvement by some arbitrary measurable lift of this pixel union."""
    assert period%2==0 and all((v+period//2)%period not in cells for v in cells)
    def value(i,j,triangle):
        lo = (i+j+triangle)//2
        hi = (i+j+period+triangle)//2
        return int(lo%period in cells)-int(hi%period in cells)
    for i in sorted(cells):
        for j in sorted(cells):
            if value(i,j,0)!=value(i,j,1):
                return ('varying',i,j)
    for i,j,k in product(sorted(cells), repeat=3):
        ij,jk,ik = value(i,j,0),value(j,k,0),value(i,k,0)
        if ij*jk and ij*jk!=ik:
            return ('inconsistent',i,j,k)
    return ('positive semidefinite',)


def palette(n):
    # The first n nonnegative integers with ternary digits restricted to 0 and 1.
    return [sum(int(bit)*3**j for j,bit in enumerate(reversed(bin(i)[2:]))) for i in range(n)]


def check_cap(M):
    cap={a for a in palette(M) if a<M}
    assert all(a==b==c for a,b,c in product(cap,repeat=3) if a+c==2*b)
    domain=set(range(M))
    color={}
    rounds=0
    while domain:
        translates=[domain.intersection((a+s)%(2*M) for a in cap) for s in range(2*M)]
        best=max(translates,key=len)
        assert len(best)*2*M >= len(domain)*len(cap)
        for a in best:
            color[a]=2*rounds + (a%2)
        domain-=best
        rounds+=1
    labels=palette(2*rounds)
    q=1 << (8*(1+max(labels))-1).bit_length()
    cells={a+4*M*labels[color[a]] for a in range(M)}
    assert {v%M for v in cells}==set(range(M)) and len(cells)==M
    T=q*M
    for a,b,c in product(cells,repeat=3):
        residue=(a+c-2*b)%T
        if residue in (0,1,T-1):
            assert a==b==c
    raw=raw_count(T,cells)
    assert raw==2*M
    mass=Fraction(raw,4*T*T)
    assert mass==Fraction(1,2*q*q*M)
    print(f"M={M}, base cap {len(cap)}, {rounds} translates, q={q}, exact Haar mass {mass}")


if __name__=="__main__":
    for m in (16,32,64):
        check_cap(m)
    for m,mask in [(8,0x4b),(16,0x14a),(24,0x406201),(8,0x7)]:
        cells={i for i in range(m) if mask & (1<<i)}
        print(f"m={m}, mask={mask:#x}, all-refinements test {kernel_test(m,cells)}")
    seeds=[(16,{1,3,6,8},Fraction(3,4)),
           (40,{0,1,8,9,12,13,14,35,36,37},Fraction(3,5))]
    for m,cells,expected in seeds:
        assert len(cells)==m//4 and {v%(m//4) for v in cells}==set(range(m//4))
        R=Fraction(raw_count(m,cells),4*m*m)*4**3
        assert R==expected
        print(f"full four-selector, grid {m}, normalized mass {R}")

