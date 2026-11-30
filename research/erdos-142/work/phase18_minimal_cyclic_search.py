for p in [3,5,7,11,13,17,19]:
 full=(1<<p)-1
 def rot(a,d):return ((a<<d)&full)|(a>>(p-d))
 data={}
 for mask in range(1,full+1,2):
  k=mask.bit_count()
  if k>(p+1)//2 or k<3:continue
  # Canonicalize under rotations and reflections? All fixed 0 only, feasible.
  R=[rot(mask,d) for d in range(1,(p+1)//2)]
  sig=(k,tuple((mask&r).bit_count() for r in R))
  a=sum((mask&r&rot(mask,p-d)).bit_count() for d,r in enumerate(R,1))
  if sig not in data:data[sig]=[a,a]
  else:data[sig]=[min(a,data[sig][0]),max(a,data[sig][1])]
 adm=[(k,v[1]) for (k,s),v in data.items() if v[0]==0]
 diff=[(k,q) for k,q in adm if q]
 print(p,max((k for k,_ in adm),default=2),len(diff),min(diff,default=None),max(diff,default=None),flush=True)
