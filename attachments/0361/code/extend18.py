"""Which peelable 18-point sets of (Z/7)^2 extend to a peelable 19-point set?
Take every one-point deletion of each of the 89 class reps (data/enum19.json), canonicalize
under AGL(2,7). Every 18-subset of a 19-set is the image of a deletion of a rep."""
import json, numpy as np
from group import Group
from symm import agl_perms
G = Group([7, 7]); perms = agl_perms(G, [((0, 1), 7)])
def canon(pts):
    imgs = np.sort(perms[:, pts], axis=1)
    i = np.lexsort(imgs.T[::-1])[0]
    return tuple(int(v) for v in imgs[i]), len(np.unique(imgs, axis=0))
cat = json.load(open('../data/enum19.json'))
ext = {}
for c in cat['classes']:
    R = [G.idx[tuple(e)] for e in c['rep']]
    for q in R:
        k, orb = canon([v for v in R if v != q]); ext[k] = orb
print('18-classes that extend to 19:', len(ext), 'labelled:', sum(ext.values()))
json.dump(dict(n_classes=len(ext), labelled=sum(ext.values()), reps=[[G.elems[q] for q in k] for k in ext]), open('../data/extend18.json', 'w'))
