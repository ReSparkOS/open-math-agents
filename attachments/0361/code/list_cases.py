import sys
from group import Group
from symm import agl_perms, prefix_reps
G = Group([7,7,3]); perms = agl_perms(G, [((0,1),7), ((2,),3)])
k = int(sys.argv[1])
for i,(pre,st) in enumerate(prefix_reps(perms, G.n, k)):
    print(i, [G.elems[p] for p in pre], 'stab', st)
