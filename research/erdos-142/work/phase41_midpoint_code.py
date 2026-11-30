"""Exact worked example of the affine three-chart reduction. Python stdlib only."""
from collections import Counter
from itertools import combinations, product
from random import Random


def cap(a):
    s=set(a)
    return all((u+w)%2 or (u+w)//2 not in s for u,w in combinations(s,2))


def digits(x,k):
    return tuple((x>>(2*i))&3 for i in range(k))


def main():
    exponent=521
    p=(1<<exponent)-1
    ll=4
    for _ in range(exponent-2):
        ll=(ll*ll-2)%p
    assert ll==0  # Lucas-Lehmer with prime exponent 521
    k=261
    A=(0,4,6,7,9,13,15,16,27)
    original={(x,y,z) for x,y,z in product(A,repeat=3) if x+z-2*y==1}
    assert cap(A) and len(original)==24
    rng=Random(14241)
    for attempt in range(1,200):
        a=rng.randrange(1,p)
        b0,b1=rng.randrange(p),rng.randrange(p)
        shifts=(b0,b1,(2*b1-b0-a)%p)
        charts=[{x:(a*x+b)%p for x in A if 2*((a*x+b)%p)<p} for b in shifts]
        triples=list(product(*(d.keys() for d in charts)))
        inherited=original.intersection(triples)
        if len(inherited)>=7 and min(map(len,charts))>=3:
            break
    else:
        raise AssertionError("failed to find fixture")
    tags=(0,4,9)
    encoded={(i,x):256*rep+tags[i] for i,d in enumerate(charts) for x,rep in d.items()}
    site_set=set(encoded.values())
    assert len(site_set)==len(encoded) and cap(site_set)
    expected_pairs={(encoded[0,x],encoded[2,z]) for x,y,z in inherited}
    actual_pairs={(x,z) for x in site_set for z in site_set if x%256==0 and z%256==9 and
                  (x+z-1)//2 in site_set}
    assert expected_pairs==actual_pairs
    all_pairs=sum((x+z)%2 and (x+z)//2 in site_set for x,z in combinations(site_set,2))
    assert all_pairs==len(inherited)
    code={(i,x):digits(rep,k) for i,d in enumerate(charts) for x,rep in d.items()}
    min_dist=min(sum(a!=b for a,b in zip(left,right)) for left,right in combinations(code.values(),2))
    false_hits=[]
    carry_counts=[]
    for x,y,z in triples:
        left,mid,right=code[0,x],code[1,y],code[2,z]
        residues=[(u+w-2*v)%4 for u,v,w in zip(left,mid,right)]
        count=residues.count(2)
        if (x,y,z) in original:
            assert count==0
            carry_counts.append(sum(r!=0 for r in residues))
        else:
            assert count>0
            false_hits.append(count)
    assert 3*min_dist>2*k and 8*min(false_hits)>k
    k16=(exponent+3)//4
    h16={(i,x):tuple((rep>>(4*j))&15 for j in range(k16))
         for i,d in enumerate(charts) for x,rep in d.items()}
    def misses(roles,sites):
        u,v,w=(h16[i,x] for i,x in zip(roles,sites))
        return sum((a+c-2*b)%16 not in (0,1,15) for a,b,c in zip(u,v,w))
    internal=[misses((i,i,i),sites) for i,d in enumerate(charts)
              for sites in product(d,repeat=3) if len(set(sites))>1]
    cross=[misses((0,1,2),sites) for sites in triples if sites not in original]
    assert all(misses((0,1,2),sites)==0 for sites in inherited)
    d16=min(sum(a!=b for a,b in zip(u,v)) for u,v in combinations(h16.values(),2))
    assert min(internal+cross)>k16//2
    print(f"base16 digits={k16}, minimum site distance={d16}, internal nonconstant triples={len(internal)}, smallest rejected digits internal={min(internal)}, cross={min(cross)}")
    print(f"prime=2^521-1; base-four positions={k}; deterministic draw={attempt}")
    print(f"original ordered rows={len(original)}; chart sizes={list(map(len,charts))}; exact output rounded pairs={all_pairs}")
    print(f"minimum pairwise digit distance={min_dist}/{k}; false triples={len(false_hits)}; smallest mismatch count={min(false_hits)}/{k}")
    print(f"true triples all have zero mismatches; nonzero-carry counts range from {min(carry_counts)} to {max(carry_counts)}")


if __name__=="__main__":
    main()

