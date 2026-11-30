from itertools import combinations
from collections import defaultdict
for p,k in [(11,4),(13,4),(17,5),(19,5),(19,6),(23,5),(23,6),(23,7),(29,6)]:
 dic={}
 full=(1<<p)-1
 def rot(a,d):return ((a<<d)&full)|(a>>(p-d))
 def ap(a):return sum((a&rot(a,j)&rot(a,p-j)).bit_count() for j in range(1,(p+1)//2))
 for S in combinations(range(1,p),k-1):
  a=sum(1<<x for x in S)+1
  c=ap(a)
  sig=tuple((a&rot(a,j)).bit_count() for j in range(1,(p+1)//2))
  d=dic.setdefault(sig,[None,0,None]); 
  if c==0:d[0]=(0,)+S
  if c>d[1]:d[1]=c;d[2]=(0,)+S
 good=[(c,a,b) for a,c,b in dic.values() if c and a]
 print(p,k,max(good,default=None),flush=True)
