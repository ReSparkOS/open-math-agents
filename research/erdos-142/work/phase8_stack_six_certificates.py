"""Verify exact counts on all side-six phases of the pruned two-slice stack."""

from itertools import combinations, product
from fractions import Fraction

from phase8_stack_phase_chambers import chambers, pair_capacity


def all_pair_choices(masks, max_loss):
    groups=[]
    for i,j in product(range(3),repeat=2):
        ids=[6*(i+3*a)+j+3*b for a,b in product(range(2),repeat=2)]
        lists=[[k for k in ids if m>>k & 1] for m in masks]
        best=max(map(len,lists))
        choices={(best,0,0)}
        for side,opts in enumerate(lists):
            for n in range(1,len(opts)+1):
                for kept in combinations(opts,n):
                    value=sum(1<<p for p in kept)
                    choices.add((best-n,value if side==0 else 0,value if side==1 else 0))
        groups.append(sorted(choices))
    out=[(0,0,0)]
    for group in groups:
        out=[(loss+d,a|b,c|e) for loss,a,c in out for d,b,e in group
             if loss+d<=max_loss]
    return [(a,b) for d,a,b in out if d==max_loss]


BASES=tuple(product(range(3),repeat=3))
CENTRES=[[(i,BASES.index(tuple((2*y-x)%3 for x,y in zip(a,b))))
          for i,a in enumerate(BASES) if a!=b and a<tuple((2*y-x)%3 for x,y in zip(a,b))]
         for b in BASES]


def physical_mask(choices):
    return sum(m << (36*(k+3*j)) for k,pair in enumerate(choices) for j,m in enumerate(pair))


def allowed_ranks(mask):
    # In Z/6=Z/2 × Z/3, endpoints must have identical parity; the midpoint
    # can have any parity. Opposite lifts of the same base must remain tied.
    labels=[0]*27
    occupied=mask
    while occupied:
        bit=occupied & -occupied
        z,xy=divmod(bit.bit_length()-1,36)
        x,y=divmod(xy,6)
        base=(x%3)*9+(y%3)*3+z%3
        parity=(x%2)*4+(y%2)*2+z%2
        labels[base] |= 1<<parity
        occupied-=bit
    rounds=[]
    while any(labels):
        exposed=[k for k,row in enumerate(CENTRES)
                 if labels[k] and not any(labels[i]&labels[j] for i,j in row)]
        if not exposed:
            return None
        rounds.append(exposed)
        for k in exposed:
            labels[k]=0
    return rounds


RANK_WITNESSES = (
    0x40408000060088000061c88001c31a00001813a0000181020000,
    0x6083c00006083c00006183c00101320000101320000101220000,
    0x6103c20007101c20007102c201012a00001802a00001402a0000,
    0x21054200021014200021004200850900001850f00001c50f0000,
    0x1c22200001812a00001022201460200001842200001462a0000,
    0x1412200001400200001c00a01860b00001c70b00001c5030000,
    0x1810200001c02200001c10201870708001c6030800187030800,
    0x1c40700001840700001840300860108000c60508000c7050800,
)
LINE_ONLY = {
    (0,2,1): 0x31804200031010200031004201c40700001840f00001c40f0000,
    (1,3,2): 0x1c40300001c50700001c40300c70108000860108000c7010800,
}


def check_witness(mask, offered, full_height):
    layers = [(mask>>(36*k)) & ((1<<36)-1) for k in range(6)]
    assert all(m & ~offered[k//3] == 0 for k,m in enumerate(layers))
    for i,j,k in product(range(3),repeat=3):
        fibre = sum(1<<(6*(i+3*a)+j+3*b) for a,b in product(range(2),repeat=2))
        assert not (layers[k]&fibre and layers[k+3]&fibre)
    points = {(x,y,z) for x,y,z in product(range(6),repeat=3)
              if layers[z]>>(6*x+y) & 1}
    assert len(points)==mask.bit_count()
    if full_height:
        rounds=allowed_ranks(mask)
        assert rounds
        heights={BASES[p]:3**(len(rounds)-index)
                 for index,group in enumerate(rounds) for p in group}
        h=lambda p: heights[tuple(i%3 for i in p)]
    for a in points:
        for b in points:
            c=tuple((2*y-x)%6 for x,y in zip(a,b))
            if c not in points:
                continue
            if full_height:
                gain=h(a)+h(c)-2*h(b)
                assert gain>=0 if a==c else gain>0
            elif a!=b and all((x-y)%2==0 for x,y in zip(a,b)):
                raise AssertionError("A complete order-three line survived.")


def excluded(ms, loss):
    full=all_pair_choices(ms,0)
    if loss==0:
        candidates=product(full,repeat=3)
    else:
        assert loss==1
        short=all_pair_choices(ms,1)
        candidates=(v for pos in range(3) for v in product(
            *(short if k==pos else full for k in range(3))))
    count=0
    for choice in candidates:
        count+=1
        assert allowed_ranks(physical_mask(choice)) is None
    return count


def verify():
    from phase8_stacking_slices import complete_line
    line_total=rank_total=Fraction(0)
    expected=(33,36,39,37,33,36,39,38)
    for (label,area,_,_,ms),w,n in zip(chambers(),RANK_WITNESSES,expected,strict=True):
        assert w.bit_count()==n
        check_witness(w,ms,True)
        line=LINE_ONLY.get(label,w)
        check_witness(line,ms,False)
        cap=3*pair_capacity(ms)
        assert line.bit_count()==cap-int(label==(0,2,1))
        if label==(0,2,1):
            full=all_pair_choices(ms,0)
            for a,b,c in product(full,repeat=3):
                assert complete_line(a[0],c[0],b[1]) or complete_line(b[0],a[1],c[1])
        for loss in range(cap-n):
            cnt=excluded(ms,loss)
            assert cnt==(4096 if loss==0 else 184320)
        line_total+=area*line.bit_count()/216
        rank_total+=area*n/216
        print(label, line.bit_count(), n)
    assert line_total==Fraction(293,1728) and rank_total==Fraction(97,576)
    print('Sharp single-grid relaxations:',line_total,rank_total)


if __name__=='__main__':
    assert __debug__
    verify()
