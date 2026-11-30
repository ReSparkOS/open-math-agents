import sys, time
from group import Group
from symm import agl_perms, prefix_reps
G = Group([7,7,3]); t=time.time()
perms = agl_perms(G, [((0,1),7), ((2,),3)])
print(len(perms), time.time()-t)
for k in (1,2,3):
    c = list(prefix_reps(perms, G.n, k)); print(k, len(c), time.time()-t, flush=True)
