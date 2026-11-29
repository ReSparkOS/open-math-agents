"""Build the exact common-curvature SDP for a fixed union of rational cells.

Requires z3-solver. --smt saves its rational polynomial feasibility form,
with PSD encoded using all principal minors. --solve checks exact feasibility.
The input uses the same `pieces` and `planes` as phase8_quadratic_transfer.py;
all heights are synthesis variables. The default geometry is EHPS at trim 1/60.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import z3
from phase8_quadratic_transfer import Tile, det, dot, ehps


def psd(matrix):
    for k in range(1,len(matrix)+1):
        for sub in combinations(range(len(matrix)),k):
            yield det([[matrix[i][j] for j in sub] for i in sub])>=0


def build(geometry,isotropic=False,trace_limit=None):
    d=len(geometry['pieces'][0]['planes'][0])-1
    eye=[[2*int(i==j) for j in range(d)] for i in range(d)]
    tile=Tile(dict(Q=eye,pieces=[dict(planes=p['planes'],linear=[0]*d,constant=0)
                                for p in geometry['pieces']]))
    unknown={(i,j):z3.Real(f'Q{i}_{j}') for i in range(d) for j in range(i,d)}
    q=eye if isotropic else [[unknown[tuple(sorted((i,j)))] for j in range(d)] for i in range(d)]
    diff=[[q[i][j]-eye[i][j] for j in range(d)] for i in range(d)]
    solver=z3.SolverFor('QF_LRA' if isotropic else 'QF_NRA')
    if not isotropic: solver.add(list(psd(diff)))
    if trace_limit is not None: solver.add(sum(q[i][i] for i in range(d))<=trace_limit)
    affine=[[z3.Real(f'a{i}_{j}') for j in range(d+1)] for i in range(len(tile.pieces))]
    solver.add(affine[0][-1]==0)
    u=[z3.Real(f'w{j}') for j in range(2*d)]
    stats={'empty':0,'local':0,'cone':0}
    for index,(cells,c) in enumerate(tile.branches()):
        if cells[0]==cells[1]==cells[2] and not any(c):
            stats['local']+=1; continue
        rows=tile.constraints(cells,c)
        check=z3.SolverFor('QF_LRA'); check.add([dot(a,u)>b for a,b in rows])
        status=check.check()
        if status==z3.unsat:
            stats['empty']+=1; continue
        assert status==z3.sat
        stats['cone']+=1
        ai,aj,ak=[affine[p] for p in cells]
        qc=[dot(row,c) for row in q]
        lin=[qc[j]+a[j]-aj[j] for a in (ai,ak) for j in range(d)]
        constant=-dot(qc,c)/2+dot(aj[:-1],c)+ai[-1]+ak[-1]-2*aj[-1]
        lam=[z3.Real(f'lambda{index}_{r}') for r in range(len(rows))]
        solver.add([v>=0 for v in lam])
        v=[(lin[j]-dot(lam,[a[j] for a,b in rows]))/2 for j in range(2*d)]
        slack=constant+dot(lam,[b for a,b in rows])
        if isotropic:
            solver.add([x==0 for x in v]);solver.add(slack>=0)
        else:
            solver.add([v[j]+v[d+j]==0 for j in range(d)])
            cone=[[diff[i][j]/2 for j in range(d)]+[v[i]] for i in range(d)]
            cone.append(v[:d]+[slack]);solver.add(list(psd(cone)))
    return solver,q,affine,stats


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tile',type=Path)
    parser.add_argument('--isotropic',action='store_true')
    parser.add_argument('--trace-at-most',type=F)
    parser.add_argument('--smt',type=Path)
    parser.add_argument('--solve',action='store_true')
    parser.add_argument('--timeout-ms',type=int)
    args=parser.parse_args()
    geometry=json.loads(args.tile.read_text()) if args.tile else ehps()
    s,q,aff,stats=build(geometry,args.isotropic,args.trace_at_most)
    print(stats)
    if args.smt: args.smt.write_text(s.to_smt2())
    if not args.solve: return
    if args.timeout_ms: s.set(timeout=args.timeout_ms)
    status=s.check(); print(status)
    if status==z3.sat:
        model=s.model()
        for row in q+aff:
            print([str(v) if isinstance(v,int) else model.eval(v,model_completion=True).sexpr() for v in row])
    elif status==z3.unknown: print(s.reason_unknown())


if __name__=='__main__': main()
