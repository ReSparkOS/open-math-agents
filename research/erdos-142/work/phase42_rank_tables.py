"""Unbounded integer addition-table capacity via sorted tables and exact row spans."""
from collections import Counter
from itertools import combinations
from functools import reduce
from math import gcd
import sys


def normalize(row):
    d = reduce(gcd, row, 0)
    if d:
        return tuple(x // d for x in row)
    return tuple(row)


def eliminate(row, basis):
    row = tuple(row)
    for pos, piv in basis:
        if row[pos]:
            m, n = piv[pos], row[pos]
            row = normalize([m*a-n*b for a,b in zip(row,piv)])
    return row


def contradiction(s, table):
    width = 3*s
    basis = []
    for row_indices in table:
        v = [0]*width
        i,j,k = row_indices
        v[i],v[s+j],v[2*s+k] = 1,1,-1
        v = eliminate(v,basis)
        if any(v):
            pivot = next(j for j,x in enumerate(v) if x)
            basis.append((pivot,v))
            basis.sort()
    for role in range(3):
        for i,j in combinations(range(s),2):
            v = [0]*width
            v[role*s+i],v[role*s+j] = 1,-1
            if not any(eliminate(v,basis)):
                return "coincidence"
        for ends in combinations(range(s),2):
            for middle in range(s):
                if middle in ends:
                    continue
                v = [0]*width
                v[role*s+ends[0]],v[role*s+ends[1]],v[role*s+middle] = 1,1,-2
                if not any(eliminate(v,basis)):
                    return "progression"
    return None


def one_size(s, target):
    options = [[] for _ in range(s+1)]
    for size in range(s+1):
        for js in combinations(range(s),size):
            for ks in combinations(range(s),size):
                options[size].append(tuple(zip(js,ks)))
    stats = Counter()
    def walk(i, floors, need, table):
        if not need:
            how = contradiction(s,table)
            if how is None:
                raise RuntimeError(("realizable table",s,table))
            stats[how] += 1
            return
        for size in range(max(0,need-(s-i-1)*s),min(s,need)+1):
            for row in options[size]:
                if any(k<=floors[j] for j,k in row):
                    continue
                bounds=list(floors)
                for j,k in row:
                    for col in range(j,s):
                        bounds[col]=max(bounds[col],k)
                walk(i+1,bounds,need-size,table+[(i,j,k) for j,k in row])
    walk(0,[-1]*s,target,[])
    return dict(sorted(stats.items()))


def verify_witness(X,Y,Z):
    for role in (X,Y,Z):
        assert all((a+b)%2 or (a+b)//2 not in role for a,b in combinations(role,2))
    return sum(x+y in Z for x in X for y in Y)


if __name__ == "__main__":
    known=[((0,1),(0,1),(0,1)),((0,1,3),(0,1,3),(1,3,4)),
           ((0,1,3,4),(0,1,4,5),(1,4,5,8)),
           ((0,1,3,4,9),(0,1,3,8,9),(1,3,4,9,12))]
    last=int(sys.argv[1]) if len(sys.argv)>1 else 5
    for X,Y,Z in known[:last-1]:
        n=len(X); score=verify_witness(X,Y,Z)
        print(f"s={n}, attained={score}, witnesses={X,Y,Z}, all sorted {score+1}-row tables excluded={one_size(n,score+1)}",flush=True)

