"""Exact sign test on gap directions and a referee for the matching count."""
from collections import Counter
from itertools import combinations, product
from random import Random


def is_cap(s):
    return all((x+y)%2 or (x+y)//2 not in s for x,y in combinations(s,2))


def delta(x,y):
    return tuple(a-b for a,b in zip(x,y))


def positive_differences(vertices):
    return sorted({delta(x,y) for x,y in combinations(sorted(vertices,reverse=True),2)})


def selector(directions):
    """All signs, with no geometric assumptions; give one legal selector if any."""
    for signs in product((1,-1),repeat=len(directions)):
        points = [(0,0,0)] + [tuple(s*a for a in v) for s,v in zip(signs,directions)]
        # Base seven is injective on midpoint defects with coefficients in [-4,4]
        # for a zero evaluation, by successive reduction modulo seven.
        S = {v[0]+7*v[1]+49*v[2] for v in points}
        if is_cap(S):
            return points
    return None


def cube_check():
    cube=list(product((0,1),repeat=3))
    gaps=positive_differences(cube)
    assert len(gaps)==13 and selector(gaps) is None
    assert all(selector(positive_differences(cube[:i]+cube[i+1:])) for i in range(8))
    missing=(1,-1,1)
    chosen=selector([v for v in gaps if v!=missing])
    assert chosen
    both=set(chosen)|{tuple(-a for a in v) for v in chosen}
    clean=[(x,y) for x,y in combinations(cube,2) if delta(x,y) not in both]
    assert len(clean)==1
    print("cube: all 8192 complete sign selections fail; each of 8 seven-site deletions works")
    print(f"one missing comparison is attainable: {clean[0]}")


def counts(A,Z,z):
    assert is_cap(A) and is_cap(Z) and z in Z
    h=len(A)
    D=({w-z for w in Z}|{z-w for w in Z})-{0}
    m=len(D)
    if not m:
        return
    H=sum(x-y not in D for x,y in combinations(A,2))
    g=h*(h-1)-2*H
    squares=Counter()
    for d in D:
        for x in A:
            if x+d not in A:
                continue
            for v in A:
                if v-x in D and v+d in A:
                    squares[d,v-x]+=1
    Q=sum(squares.values())
    cubes=sum(s*(s-1) for s in squares.values())
    assert m*Q>=g*g-m*g-2*H*h*m
    assert m*m*cubes>=Q*Q-Q*m*m
    assert cubes<=56*H*h*h
    if not H:
        assert g*g<=m*m*m+m*g
    if h<=m and h**4>=256*m**3:
        assert 4096*H*m**4>=h**6


def random_cap(rng,limit,length):
    values=list(range(-limit,limit+1))
    rng.shuffle(values)
    s={0}
    for v in values:
        if is_cap(s|{v}):
            s.add(v)
        if len(s)>=length:
            break
    return s


if __name__=="__main__":
    cube_check()
    rng=Random(14444)
    for _ in range(400):
        A=random_cap(rng,25,rng.randint(4,11))
        Z=random_cap(rng,30,rng.randint(4,12))
        counts(A,Z,rng.choice(sorted(Z)))
    print("all three integer square/cube counting inequalities passed on 400 independently drawn cap pairs")
