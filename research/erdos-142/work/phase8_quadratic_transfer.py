"""Exact certificates for all continuum midpoint rows on open rational polytopes.

With Python 3 and z3-solver, create a certificate with `generate cert.json`.
Replay it with `verify cert.json` (standard library only). Both default to
the positive-epsilon EHPS planar example; `--tile input.json` selects a tile.
Each piece has planes [normal..., lower_bound], linear height coefficients,
and a constant, in addition to the global common quadratic matrix Q. The unit
cube walls are supplied automatically. Disjoint interiors allow volumes to add.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


def ehps(eps=F(1,60)):
    a = 24/eps**2
    high = [(1,1,F(7,6)+eps),(-1,-1,-F(17,12))]
    def piece(planes, right):
        return dict(planes=planes, linear=[-6*right,0], constant=F(3,2)*right)
    return dict(Q=[[a+6,a],[a,a]], pieces=[
        piece([(1,0,F(1,2)),(1,1,F(2,3)),(-1,-1,-F(7,6))],1),
        piece([(1,0,F(1,2)),(0,-1,-F(1,2))]+high,1),
        piece([(-1,0,-F(1,2)),(0,1,F(1,2)),(2,1,F(3,2)+eps)]+high,0)])


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)), F(0))


def det(m):
    if len(m)==0: return F(1)
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in m[1:]])
               for j,x in enumerate(m[0]))


class Tile:
    def __init__(self, data):
        self.q=[[F(x) for x in row] for row in data['Q']]
        self.d=d=len(self.q)
        assert d>0 and all(len(row)==d for row in self.q)
        assert all(self.q[i][j]==self.q[j][i] for i,j in product(range(d),repeat=2))
        for size in range(1,d+1):
            for sub in combinations(range(d),size):
                assert det([[self.q[i][j]-2*(i==j) for j in sub] for i in sub]) >= 0
        self.pieces=[]
        for p in data['pieces']:
            planes=[tuple(map(F,row)) for row in p['planes']]
            assert all(len(row)==d+1 for row in planes)
            for i in range(d):
                e=tuple(F(i==j) for j in range(d))
                planes.extend([e+(F(0),),tuple(-a for a in e)+(F(-1),)])
            linear=tuple(map(F,p['linear']))
            assert len(linear)==d
            self.pieces.append((planes,linear,F(p['constant'])))

    def branches(self):
        for i,k in combinations_with_replacement(range(len(self.pieces)),2):
            for j in range(len(self.pieces)):
                for carry in product((-1,0,1),repeat=self.d):
                    yield (i,j,k),carry

    def constraints(self, cells, carry):
        i,j,k=cells
        d=self.d
        zero=(F(0),)*d
        rows=[]
        for p in self.pieces[i][0]: rows.append((p[:-1]+zero,p[-1]))
        for p in self.pieces[j][0]: rows.append((p[:-1]+p[:-1],2*p[-1]+dot(p[:-1],carry)))
        for p in self.pieces[k][0]: rows.append((zero+p[:-1],p[-1]))
        return rows

    def value_gradient(self, cells, carry, point):
        i,j,k=cells
        x,z=point[:self.d],point[self.d:]
        y=[(u+v-c)/2 for u,v,c in zip(x,z,carry)]
        def height(cell,x):
            _,linear,b=self.pieces[cell]
            qx=[dot(row,x) for row in self.q]
            return dot(qx,x)+dot(linear,x)+b,[2*u+a for u,a in zip(qx,linear)]
        hx,gx=height(i,x); hy,gy=height(j,y); hz,gz=height(k,z)
        delta=[u-v for u,v in zip(x,z)]
        value=hx+hz-2*hy-dot(delta,delta)
        grad=([u-v-2*t for u,v,t in zip(gx,gy,delta)]
              + [u-v+2*t for u,v,t in zip(gz,gy,delta)])
        return value,grad


def verify_branch(tile,cells,carry,cert):
    rows=tile.constraints(cells,carry)
    pairs=[(int(k),F(v)) for k,v in cert['weights']]
    assert len(pairs)==len(dict(pairs)) and all(0<=k<len(rows) and v>0 for k,v in pairs)
    normal=[sum((w*rows[k][0][j] for k,w in pairs),F(0)) for j in range(2*tile.d)]
    if 'point' not in cert:
        assert sum(w for k,w in pairs)==1 and not any(normal)
        assert sum(w*rows[k][1] for k,w in pairs)>=0
        return 'empty'
    p=list(map(F,cert['point']))
    assert len(p)==2*tile.d
    interior=list(map(F,cert['interior']))
    assert len(interior)==len(p) and all(dot(a,interior)>b for a,b in rows)
    slacks=[dot(row,p)-b for row,b in rows]
    assert min(slacks)>=0 and all(slacks[k]==0 for k,w in pairs)
    v,g=tile.value_gradient(cells,carry,p)
    assert g==normal and v>=0,(cells,carry,p,v)
    return 'positive' if v>0 else 'zero'


def generate_branch(tile,cells,carry):
    import z3
    rows=tile.constraints(cells,carry)
    n=2*tile.d
    p=[z3.Real(f'x{j}') for j in range(n)]
    w=[z3.Real(f'w{j}') for j in range(len(rows))]
    slack=[dot(row,p)-b for row,b in rows]
    def solver(): return z3.SolverFor('QF_LRA')
    first=solver()
    first.add([u>0 for u in slack])
    first_result=first.check()
    assert first_result in (z3.sat,z3.unsat)
    open_cell=first_result==z3.sat
    s=solver()
    s.add([u>=0 for u in w])
    normal=[dot([row[j] for row,b in rows],w) for j in range(n)]
    if open_cell:
        # The gradient is affine; do not send the quadratic value to the solver.
        _,g=tile.value_gradient(cells,carry,p)
        s.add([a==b for a,b in zip(g,normal)])
        s.add([z3.And(u>=0,z3.Or(u==0,v==0)) for u,v in zip(slack,w)])
    else:
        s.add([v==0 for v in normal]); s.add(sum(w)==1)
        s.add(dot([b for row,b in rows],w)>=0)
    assert s.check()==z3.sat,(cells,carry)
    model=s.model()
    def rat(x,m=model):
        v=m.eval(x,model_completion=True)
        return F(v.numerator_as_long(),v.denominator_as_long())
    weights=[rat(v) for v in w]
    out={'weights':[[j,str(u)] for j,u in enumerate(weights) if u]}
    if open_cell:
        out['point']=[str(rat(x)) for x in p]
        strict_model=first.model()
        out['interior']=[str(rat(x,strict_model)) for x in p]
        optimum=list(map(F,out['point']))
        if tile.value_gradient(cells,carry,optimum)[0]<0:
            interior=list(map(F,out['interior']))
            theta=F(1)
            while True:
                point=[x+theta*(y-x) for x,y in zip(optimum,interior)]
                value,_=tile.value_gradient(cells,carry,point)
                if value<0: break
                theta/=2
            assert all(dot(a,point)>b for a,b in rows)
            raise ValueError(f'negative interior witness: cells={cells}, carry={carry}, '
                             f'endpoints={list(map(str,point))}, residual={value}')
    verify_branch(tile,cells,carry,out)
    return out


def run():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('action',choices=['generate','verify'])
    cli.add_argument('certificate',type=Path)
    cli.add_argument('--tile',type=Path)
    args=cli.parse_args()
    data=json.loads(args.tile.read_text()) if args.tile else ehps()
    tile=Tile(data)
    certs=[] if args.action=='generate' else json.loads(args.certificate.read_text())
    counts=dict(empty=0,zero=0,positive=0)
    for index,(cells,carry) in enumerate(tile.branches()):
        if args.action=='generate': certs.append(generate_branch(tile,cells,carry))
        counts[verify_branch(tile,cells,carry,certs[index])]+=1
    assert sum(counts.values())==len(certs)
    if args.action=='generate': args.certificate.write_text(json.dumps(certs,separators=(',',':'))+'\n')
    print(counts,'branches:',sum(counts.values()))


if __name__=='__main__': run()
