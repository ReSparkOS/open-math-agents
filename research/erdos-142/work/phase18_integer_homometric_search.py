from itertools import combinations
for m in range(8,36):
 for h in [5,6,7,8]:
  if m>22 and h>7:continue
  if m>27 and h>6:continue
  dic={}
  for mid in combinations(range(1,m-1),h-2):
   S=(0,)+mid+(m-1,)
   if S>tuple(m-1-x for x in reversed(S)):continue
   a=sum(1<<x for x in S)
   sig=bytes((a&(a>>j)).bit_count() for j in range(1,m))
   c=sum((a&(a>>j)&(a>>(2*j))).bit_count() for j in range(1,(m+1)//2))
   d=dic.setdefault(sig,[None,0,None]); 
   if c==0:d[0]=S
   if c>d[1]:d[1]=c;d[2]=S
  good=[(c,a,b) for a,c,b in dic.values() if c and a]
  if good:print(m,h,max(good),flush=True)
