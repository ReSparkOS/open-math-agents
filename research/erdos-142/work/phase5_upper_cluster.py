"""Produce witnesses for a fixed upper-edge cut and a new interior 00 region."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys
from phase3_orbit_local import Section, template
from phase3_patch_coupled import peel

TILES={(7,11),(8,11),(9,10)}


def insert(x,y,name):
    a,b=24*x,24*y
    if name=='tiles':
        return (int(a),int(b)) in TILES
    in_box=7<a<10 and 10<b<12
    if name=='hull':
        return in_box and a+2*b>29 and a+b<21
    return in_box


def main():
    shapes=('tiles','hull','box')
    todo=set(product((0,1,2,3,4),(0,1),shapes))
    rows=[]
    for q in (24,36,48):
        for u,v in ((F(1,7),F(2,11)),(F(5,7),F(7,11))):
            if not todo:
                break
            group=Section(q)
            points=[((i+u)/q,(j+v)/q) for i,j in product(range(q),repeat=2)]
            old={i for i,(x,y) in enumerate(points) if template(x,y,F(1,10000))}
            adds={sh:sum(1<<i for i,(x,y) in enumerate(points) if insert(x,y,sh)) for sh in shapes}
            bases={}
            for d,low in {key[:2] for key in todo}:
                take=[i for i in old if sum(points[i])<=F(17,12)-F(d,48) and
                      (not low or tuple(int(24*c) for c in points[i])!=(15,1))]
                bases[d,low]=sum(1<<i for i in take)
            answers=[]
            cores=[]
            passing=set()
            for key in sorted(todo):
                d,low,sh=key
                pts=bases[d,low]|adds[sh]
                ref=next((i for i,c in enumerate(cores) if c&pts==c),None)
                if ref is None:
                    bad,layers=peel(group,pts)
                    if bad:
                        ref=len(cores)
                        cores.append(bad)
                    else:
                        ref=layers
                        passing.add(key)
                answers.append([key,pts.bit_count()-len(old),ref])
            print(q,u,v,'tested',len(todo),'survive',len(passing),'cores',len(cores),flush=True)
            rows.append(dict(q=q,u=str(u),v=str(v),answers=answers,cores=[format(c,'x') for c in cores]))
            todo=passing
    return dict(stages=rows,remaining=sorted(todo))


if __name__=='__main__':
    Path(sys.argv[1]).write_text(json.dumps(main(),separators=(',',':'))+'\n',encoding='utf8')
