import digit_orbit as d
from functools import cache
from collections import Counter
edges=list(d.rules)
def build(must=0,may=(1<<19)-1):
    if may.bit_count()<=10:return 's'
    viable=[]
    for n,e in enumerate(edges):
        if e&may!=e:continue
        missing=e & ~must
        if not missing: return n
        viable.append(missing)
    counts=Counter()
    for missing in viable:
        for i in range(19):
            if missing&(1<<i):counts[i]+=6**(5-missing.bit_count())
    j=max(counts,key=counts.get)
    return (j,build(must|(1<<j),may),build(must,may^(1<<j)))
tree=build()
nodes=set()
def check(t):
    if type(t)!=tuple:return 1
    nodes.add(t); return 1+check(t[1])+check(t[2])
print('size',check(tree),'unique inner',len(nodes))
