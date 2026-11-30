"""Optional independent Z3 census for the radius-three face certificates.
Requires z3-solver (or work/board-0086-review/lib). Run python work/phase24_face_z3_referee.py.
"""
from itertools import combinations,product
from pathlib import Path
import sys
try:
    import z3
except ImportError:
    sys.path.insert(0,str(Path(__file__).parent/'board-0086-review'/'lib'))
    import z3
import contextlib,io
from phase24_sharp_face_discharge import check

def add(a,b): return tuple(x+y for x,y in zip(a,b))
E=((1,0,0),(0,1,0),(0,0,1))
O=(0,0,0)
D=E+tuple(tuple(-a for a in e) for e in E)
U=[p for p in product(range(-3,4),repeat=3) if sum(map(abs,p))<=3]
def count(bs): return z3.Sum([z3.If(b,1,0) for b in bs])
def solve(d):
    s=z3.Solver()
    x={q:z3.Bool(str(q)) for q in U}
    for a,b in combinations(U,2):
        m=add(a,b)
        if any(c%2 for c in m): continue
        s.add(z3.Not(z3.And(x[a],x[b],x[tuple(c//2 for c in m)])))
    for p in product((-1,0),repeat=3):
        s.add(z3.Not(z3.And(*[x[add(p,v)] for v in product((0,1),repeat=3)])))
    s.add(x[O])
    for i,u in enumerate(D): s.add(x[u] if i<d else z3.Not(x[u]))
    def degree(p): return count([x[add(p,u)] for u in D])
    def vertex(p):
        g=degree(p)
        f=count([z3.And(x[add(p,u)],x[add(p,v)],x[add(add(p,u),v)])
            for u,v in combinations(D,2) if add(u,v)!=O])
        return z3.If(g==0,0,z3.If(g==1,1,z3.If(g==2,2,4)))+f
    desc=[vertex(O)]+[vertex(u) for u in E[:d]]
    for a,b in combinations(E[:d],2):
        c=add(a,b)
        desc.append(z3.If(x[c],count([degree(p)==2 for p in (O,a,b,c)]),-1))
    expr=[z3.Int('sig'+str(i)) for i in range(len(desc))]
    s.add(*[v==p for v,p in zip(expr,desc)])
    results=set()
    while (status:=s.check())==z3.sat:
        model=s.model()
        row=[model.eval(p).as_long() for p in expr]
        results.add((row[0],tuple(sorted(row[1:d+1])),tuple(sorted(k for k in row[d+1:] if k>=0))))
        s.add(z3.Or(*[v!=b for v,b in zip(expr,row)]))
    assert status==z3.unsat
    return results
if __name__=='__main__':
    with contextlib.redirect_stdout(io.StringIO()): original=check()
    total=set()
    for d in range(4):
        patterns=solve(d)
        print("Degree",d,"full lattice occupancy signatures:",len(patterns),flush=True)
        total|=patterns
    assert total==original
    print("Independent full lattice SAT classification matches all",len(total),"signatures.")
