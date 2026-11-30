"""Exact checks for fixed-norm tensor slicing, cyclic role balancing, and radix carries."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def plus(x, y):
    return tuple(a+b for a,b in zip(x,y))


def norm(x):
    return sum(v*v for v in x)


def tensor_slices():
    X, Y, Z = (0,1,3,4), (0,1,4,5), (1,4,5,8)
    for k in (1,2,3):
        fibers = []
        for role in (X,Y,Z):
            by_norm = defaultdict(list)
            for v in product(role, repeat=k):
                by_norm[norm(v)].append(v)
            fibers.append(by_norm)
        rows = Counter()
        outputs = set(product(Z,repeat=k))
        for x,y in product(product(X,repeat=k),product(Y,repeat=k)):
            z = plus(x,y)
            if z in outputs:
                rows[norm(x),norm(y),norm(z)] += 1
        assert sum(rows.values()) == 10**k
        norms, count = rows.most_common(1)[0]
        layers = [f[r] for f,r in zip(fibers,norms)]
        sx,sy,sz=norms
        pads = [(1,)*sy+(0,)*sx+(1,)*sz, (0,)*sy+(1,)*sx+(-1,)*sz,
                (1,)*sy+(1,)*sx+(0,)*sz]
        lifted = [{v+pad for v in layer} for layer,pad in zip(layers,pads)]
        assert {norm(v) for layer in lifted for v in layer} == {sum(norms)}
        assert sum(plus(x,y) in lifted[2] for x,y in product(*lifted[:2])) == count
        print(f"k={k}, genuine rows={10**k}, occupied norm triples={len(rows)}, "
              f"largest triple={norms}, rows={count}, layer sizes={list(map(len,layers))}")


def cyclic_roles():
    # Zero-sum form, each layer already on a centered sphere; deliberately unequal sizes.
    A=((-1,0),(0,1),(1,0))
    B=((-1,0),(0,1))
    C=((1,-1),(-1,-1))
    assert all(len({norm(v) for v in s})==1 for s in (A,B,C))
    def nrows(a,b,c):
        return sum(tuple(-t for t in plus(x,y)) in c for x,y in product(a,b))
    w=nrows(A,B,set(C))
    out = [{x+y+z for x,y,z in product(*order)} for order in ((A,B,C),(B,C,A),(C,A,B))]
    assert list(map(len,out)) == [12]*3
    assert len({norm(v) for role in out for v in role})==1
    assert nrows(*out)==w**3
    print(f"three cyclic blocks: layer sizes 3/2/2, base rows={w}, balanced size=12, rows={w**3}")


def complete_carries():
    tests=0
    for b in range(2,8):
        for d in range(1,5):
            Q=b**d
            if Q>180:
                continue
            counts=Counter()
            for x,y in product(range(Q),repeat=2):
                a,c,e,word=x,y,0,[]
                for _ in range(d):
                    e=(a%b+c%b+e)//b
                    word.append(e)
                    a//=b
                    c//=b
                counts[tuple(word)] += 1
            for word in product((0,1),repeat=d):
                e=0
                predicted=1
                for f in word:
                    predicted*=b*(b+(1 if e==f else -1))//2
                    e=f
                assert predicted==counts[word]
                tests+=1
            assert Fraction(max(counts.values()),Q**2)==Fraction(b+1,2*b)**d
    print(f"all {tests} full-word multiplicities match the transition product")


if __name__=="__main__":
    tensor_slices()
    cyclic_roles()
    complete_carries()
