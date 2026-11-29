"""Exact whole-chamber gain tests for the quarter-shift stack on the 6-grid.

The retained sites may vary with the phase.  --search uses SciPy as a search
tool and checks positive primal integer witnesses by direct substitution.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, permutations, product
from functools import lru_cache
from math import lcm
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp, linprog
from scipy.sparse import csr_matrix
from phase8_stack_phase_chambers import chambers
from phase8_stack_six_search import sites_and_conflicts


def make_rows(vertices, masks):
    pts, basic = sites_and_conflicts(masks)
    ids = {p: i for i, p in enumerate(pts)}
    folds = [(sum(p), sum(p[:2]), p[0] % 3) for p in pts]
    for i, j in combinations(range(len(pts)), 2):
        x, y = pts[i], pts[j]
        if all((a-b)%3==0 for a,b in zip(x,y)) and (x[2]!=y[2] or sum(x[:2])!=sum(y[:2])):
            basic.append((i,j))
    corners = [(2*(u+v+w),2*(u+v),2*u) for u,v in vertices for w in (0,1)]
    assert all(c.denominator==1 for p in corners for c in p)
    phases = np.array(corners,dtype=np.int64)
    keys, vectors, costs = [], [], []
    for i,x in enumerate(pts):
        for j,y in enumerate(pts):
            k = ids.get(tuple((2*b-a)%6 for a,b in zip(x,y)))
            if k is None or i>=k:
                continue
            z = pts[k]
            entries = list(zip(folds[i],folds[j],folds[k]))
            cst = [a*a+c*c-2*b*b for a,b,c in entries]
            lin = [a+c-2*b for a,b,c in entries]
            keys.append(tuple(sorted((i,j,k))))
            vectors.append(cst+phases*lin)
            costs.append(sum((a-b)**2 for a,b in zip(x,z)))
    return pts,set(basic),keys,np.array(vectors),np.array(costs)


def conflict_graph(data, directions, constructive=False):
    pts, edges, keys, vecs, cost = data
    edges=edges.copy()
    if constructive:
        assert len(directions)==1
        bad=(vecs@directions[0]).min(axis=1)<cost
    else:
        bad=np.logical_and.reduce([(vecs@direction).max(axis=1)<=0 for direction in directions])
    edges.update(e for e,invalid in zip(keys,bad) if invalid)
    pairs={e for e in edges if len(e)==2}
    return sorted(e for e in edges if len(e)==2 or not pairs.intersection(combinations(e,2)))


def matrix(n,edges):
    ri,ci=zip(*[(i,v) for i,e in enumerate(edges) for v in e])
    return csr_matrix((np.ones(len(ri)),(ri,ci)),shape=(len(edges),n))


def solve(n,edges):
    A=matrix(n,edges)
    sol=milp(np.ones(n),integrality=np.ones(n),bounds=Bounds(0,1),
             constraints=LinearConstraint(A,1,np.inf),options={'mip_rel_gap':0})
    assert sol.success
    kept={i for i,x in enumerate(sol.x) if x<.5}
    assert all(not kept.issuperset(e) for e in edges)
    return kept


def certify(n, edges, cap):
    """Branch on a point. At each leaf verify an integer-scaled fractional packing.

    Coverage constraints are sum(deleted over e)>=1. LP weights only propose
    a packing; every successful bound is replayed by integer arithmetic.
    """
    budget=n-cap-1
    nodes=0
    def search(edges,budget):
        nonlocal nodes
        nodes+=1
        singles={e[0] for e in edges if len(e)==1}
        if singles:
            budget-=len(singles)
            edges=[e for e in edges if singles.isdisjoint(e)]
        if budget<0:
            return
        assert edges,"claim is false"
        arr=matrix(n,edges)
        sol=linprog(np.ones(n),A_ub=-arr,b_ub=-np.ones(len(edges)),method='highs')
        assert sol.success
        for den in (32,1024,65536,1000000):
            weights=[max(0,round(-x*den)) for x in sol.ineqlin.marginals]
            loads=[0]*n
            for edge,weight in zip(edges,weights):
                for p in edge:
                    loads[p]+=weight
            if sum(weights)>budget*max(loads):
                return
        fracs=[(min(x,1-x),j) for j,x in enumerate(sol.x) if 1e-6<x<1-1e-6]
        assert fracs,"integer counterexample to alleged capacity"
        _,v=max(fracs)
        search([e for e in edges if v not in e],budget-1)
        search([tuple(i for i in e if i!=v) for e in edges],budget)
    search(edges,budget)
    return nodes


def global_test():
    # Normalize the largest coefficient to 1 and divide the resulting three
    # squares into their six order triangles. Bisect a triangle along its
    # longest edge only if the first uniform cap exceeds 285.
    data=[make_rows(v,m) for _,_,_,v,m in chambers()]

    @lru_cache(None)
    def optimum(j,edges):
        return len(solve(len(data[j][0]),edges))

    @lru_cache(None)
    def prove(j,edges,cap):
        return certify(len(data[j][0]),edges,cap)

    def cover(vertices,depth=0):
        assert depth<=12
        directions=[]
        for vertex in vertices:
            scale=lcm(*(v.denominator for v in vertex))
            directions.append(tuple(int(v*scale) for v in vertex))
        lists=[tuple(conflict_graph(row,directions)) for row in data]
        caps=[optimum(j,e) for j,e in enumerate(lists)]
        if sum(caps)<=285:
            for j,(edges,cap) in enumerate(zip(lists,caps)):
                prove(j,edges,cap)
            return 1,sum(caps)
        _,i,j=max((sum((a-b)**2 for a,b in zip(vertices[i],vertices[j])),i,j)
                  for i,j in combinations(range(3),2))
        k=3-i-j
        mid=tuple((a+b)/2 for a,b in zip(vertices[i],vertices[j]))
        left,cap1=cover((vertices[i],vertices[k],mid),depth+1)
        right,cap2=cover((vertices[j],vertices[k],mid),depth+1)
        return left+right,max(cap1,cap2)

    total=0
    for order in permutations(range(3)):
        point=[F(0)]*3
        vertices=[]
        for i in order:
            point[i]=F(1)
            vertices.append(tuple(point))
        leaves,maximum=cover(tuple(vertices))
        print('coefficient order',order,'triangles',leaves,'upper sum',maximum,flush=True)
        total+=leaves
    print('certified six-grid upper density: 285/1728 = 95/576;',total,'coefficient triangles')


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--global',dest='all_weights',action='store_true',help='certify all positive coefficient triples')
    parser.add_argument('--weights', nargs=3,type=int, default=[1,1,1])
    parser.add_argument('--box',nargs=3,type=int,metavar=('L','U','DEN'),help='ratio box L/DEN <= A/B,A2/B <= U/DEN')
    parser.add_argument('--constructive',action='store_true')
    parser.add_argument('--prove',action='store_true')
    args=parser.parse_args()
    if args.all_weights:
        return global_test()
    directions=[args.weights]
    if args.box:
        a,b,d=args.box
        assert 0<a<=b and d>0 and not args.constructive
        directions=[(x,y,d) for x,y in product((a,b),repeat=2)]
    assert all(min(d)>0 for d in directions)
    caps=[]
    for label, _, _, vertices, masks in chambers():
        data=make_rows(vertices,masks)
        edges=conflict_graph(data,directions,args.constructive)
        n=len(data[0])
        kept=solve(n,edges)
        cap=len(kept)
        nodes=certify(n,edges,cap) if args.prove else None
        print(label,cap,nodes,hex(sum(1<<i for i in kept)),flush=True)
        caps.append(cap)
    print('sum',sum(caps),'density',F(sum(caps),1728))

if __name__=='__main__':
    assert __debug__
    main()
