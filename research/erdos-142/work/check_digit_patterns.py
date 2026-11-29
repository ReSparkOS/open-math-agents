from itertools import combinations,permutations
import math
b=19
edges={}
for length in (3,4,5):
    added=0
    for digs in combinations(range(b),length):
        mask=sum(1<<x for x in digs)
        if any(sum(1<<x for x in sub) in edges for k in range(3,length) for sub in combinations(digs,k)): continue
        vals={sum(x*b**i for i,x in enumerate(p)) for p in permutations(digs)}
        match=next(((x,y,2*y-x) for x in vals for y in vals if x<y and 2*y-x in vals),None)
        if match: edges[mask]=match; added+=1
    print('distinct-digit patterns',length,added,flush=True)
    masks=bytearray(1<<b)
    for k in edges:masks[k]=1
    for i in range(b):
        s=1<<i
        for j in range(0,len(masks),s*2):
            chunk=int.from_bytes(masks[j:j+s],'little') | int.from_bytes(masks[j+s:j+2*s],'little')
            masks[j+s:j+2*s]=chunk.to_bytes(s,'little')
    n=max(j.bit_count() for j,v in enumerate(masks) if not v)
    best=[j for j,v in enumerate(masks) if not v and j.bit_count()==n]
    print('max digits', n, 'examples',len(best), [[i for i in range(b) if best[z]>>i&1] for z in range(min(4,len(best)))],flush=True)
