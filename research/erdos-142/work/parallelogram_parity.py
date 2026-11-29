"""Search for point identifications forced by parallelogram relations in characteristic two."""
from itertools import combinations
from random import Random


def obstruction(A):
    labels = {v:i for i,v in enumerate(A)}
    rectangles = [(a,b,c,b+c-a) for a,b,c in combinations(A,3) if b+c-a in labels]
    echelon = {}
    def reduce(row, history):
        while row:
            pivot = row.bit_length()-1
            if pivot not in echelon:
                break
            prev, cert = echelon[pivot]
            row ^= prev
            history ^= cert
        return row, history
    for i,rect in enumerate(rectangles):
        row, cert = reduce(sum(1<<labels[v] for v in rect), 1<<i)
        if row:
            echelon[row.bit_length()-1] = row, cert
    choices = []
    for a,b in combinations(A,2):
        rem, cert = reduce((1<<labels[a]) | (1<<labels[b]), 0)
        if rem == 0:
            choices.append((cert.bit_count(),a,b,cert))
    if choices:
        _,a,b,cert=min(choices)
        rels=[v for i,v in enumerate(rectangles) if cert >> i & 1]
        return sorted({x for R in rels for x in R}), (a,b), rels


rng = Random(2142)
record = None
for size in (20, 30, 40, 60, 90, 120):
    for _ in range(650):
        order=list(range(size))
        rng.shuffle(order)
        A=set()
        for y in order:
            if not any(2*x-y in A or 2*y-x in A for x in A):
                A.add(y)
        out=obstruction(sorted(A))
        if out:
            key=(len(out[2]),len(out[0]),out[0][-1]-out[0][0])
            if record is None or key < record:
                record=key
                print(key,out,flush=True)
