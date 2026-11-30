"""Exact radius-three local certificates for the sharp three-shift hole count.
Run python work/phase24_sharp_face_discharge.py. Only its neighboring
phase24_face_discharge.py (also standard-library only) is imported.
"""
from collections import Counter
from itertools import combinations
from phase24_face_discharge import (
    ORIGIN, AXES, DIRECTIONS, TYPES, add, corners, links, legal_extensions, vertex_type
)

EDGE = {(1,4):3,(1,5):14,(2,4):3,(2,5):7,(3,5):3,(3,6):4,(5,6):4,(6,7):2}

def edge(t,n):
    if t==n: return 0
    return EDGE.get((t,n),0) if t<n else -EDGE.get((n,t),0)

def check():
    patterns=set()
    counts=Counter()
    least=1000
    for d in range(4):
        neighbors=AXES[:d]
        fixed={ORIGIN,*DIRECTIONS}
        first={ORIGIN,*neighbors}
        second={add(y,v) for y in neighbors for v in DIRECTIONS}-fixed
        for near in legal_extensions(first,second):
            faces=[(ORIGIN,a,b,add(a,b)) for a,b in combinations(neighbors,2) if add(a,b) in near]
            third=set()
            for y in neighbors:
                third |= corners(y,links(y,near))
            for face in faces:
                third |= {add(face[-1],v) for v in DIRECTIONS}
            third-=fixed|second
            for occupied in legal_extensions(near,third):
                t=TYPES.index(vertex_type(ORIGIN,occupied))
                neighbor_types=tuple(sorted(TYPES.index(vertex_type(y,occupied)) for y in neighbors))
                low_counts=tuple(sorted(sum(len(links(y,occupied))==2 for y in face) for face in faces))
                face_transfer=low_counts.count(2)*(2 if d==2 else -2)
                balance=14*(3-d)-sum(edge(t,s) for s in neighbor_types)-face_transfer
                assert balance>=6, (t,neighbor_types,low_counts,balance)
                patterns.add((t,neighbor_types,low_counts))
                counts[d]+=1
                least=min(least,balance)
    assert len(patterns)==54 and least==6
    print("Completions by degree:",*[counts[d] for d in range(4)])
    print("Possible rooted type, neighbor types, incident face low counts:",len(patterns))
    print("Smallest balance / denominator:",least,"/ 14")
    from itertools import product
    example=set(product((0,1),repeat=3))-{(1,1,1)}
    deficit=sum(3-len(links(x,example)) for x in example)
    assert deficit==3 and len(example)==7
    print("Sharpness witness: cube minus one site; total deficit",deficit,"on",len(example),"vertices.")
    return patterns

if __name__=="__main__": check()
