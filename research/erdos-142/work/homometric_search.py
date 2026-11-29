from itertools import combinations
def triples(s):
    return sorted((a,b,2*b-a) for a in s for b in s if a<b and 2*b-a in s)
def modfree(s,m):
    for a in s:
        for b in s:
            if a!=b and (2*b-a)%m in s: return False
    return True
best=None
for rx in range(3,24):
 for u0 in combinations(range(1,rx),1):
  X=(0,*u0,rx)
  for ry in range(rx,34):
   for v0 in combinations(range(1,ry),1):
    Y=(0,*v0,ry)
    A={x+y for x in X for y in Y}; B={x+ry-y for x in X for y in Y}
    if len(A)!=9 or len(B)!=9: continue
    if (not triples(A)) == (not triples(B)):continue
    if triples(A):A,B=B,A
    m=next(m for m in range(max(A)+1,2*max(A)+2) if modfree(A,m))
    key=(m,-len(triples(B)),max(A))
    if best is None or key<best[0]:
     best=key,(X,Y,sorted(A),sorted(B),triples(B))
print(best)
