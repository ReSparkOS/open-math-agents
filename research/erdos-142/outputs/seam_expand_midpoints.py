"""Turn a rational convex certificate into actual modular midpoint rows, in logarithmic depth."""
import json,math
from fractions import Fraction as F
from pathlib import Path
from seam_convex_obstruction_referee import ROOT,check

def expand(data):
    vertices=[(F(x,data['denominator']),F(y,data['denominator'])) for x,y,_ in data['sites']]
    labels={p:g for p,(_,_,g) in zip(vertices,data['sites'])}
    rows={}
    def average(terms,g):
        # Build a full binary averaging tree with the desired rational weights.
        weights={}
        for p,w in terms: weights[p]=weights.get(p,0)+w
        if len(weights)==1:return next(iter(weights))
        z=tuple(sum(w*p[k] for p,w in weights.items()) for k in (0,1))
        n=math.lcm(*(w.denominator for w in weights.values()))
        N=1<<(n-1).bit_length()
        runs=[(p,int(n*w)) for p,w in weights.items()]
        if N>n:runs.append((z,N-n))
        cuts=[];count=0
        for p,c in runs:
            cuts.append((count,count+c,p));count+=c
        def half(lo,hi):
            for a,b,p in cuts:
                if a<=lo and hi<=b:return p
            mid=(lo+hi)//2
            left,right=half(lo,mid),half(mid,hi)
            parent=tuple((u+v)/2 for u,v in zip(left,right))
            labels.setdefault(parent,g)
            if left!=right:rows.setdefault(parent,(left,right))
            return parent
        assert half(0,N)==z
        return z
    for p,row in zip(vertices,data['rows']):
        w=[F(t[2]) for t in row['terms']]
        a=average([(vertices[i],v) for (i,_,_),v in zip(row['terms'],w)],row['left'])
        b=average([(vertices[j],v) for (_,j,_),v in zip(row['terms'],w)],row['right'])
        assert a!=b
        rows[p]=(a,b)
    assert set(labels)==set(rows)
    # Keep only the points reachable from the distinguished proposed point.
    from seam_convex_obstruction_referee import Q
    active={Q}; todo=[Q]
    while todo:
        for child in rows[todo.pop()]:
            if child not in active:
                active.add(child);todo.append(child)
    order=sorted(active);index={p:i for i,p in enumerate(order)}
    return [[str(x),str(y),labels[x,y],*[index[q] for q in rows[x,y]]] for x,y in order]

if __name__=='__main__':
    data=json.loads((ROOT/'seam_convex_obstruction.json').read_text())
    check(data)
    out=expand(data)
    (ROOT/'seam_physical_midpoint_core.json').write_text('[\n'+',\n'.join(json.dumps(row) for row in out)+'\n]\n')
    print(len(out),'physical midpoint rows')
