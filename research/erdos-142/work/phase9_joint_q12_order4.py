"""Uncompressed 12x12 upper set. Install `ortools` and run with Python 3.

Usage: python work/phase9_joint_q12_order4.py --seconds 60 --workers 4
With --extra-lines, also enforce all order-six and order-twelve circle bounds.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement,product
from math import gcd
from ortools.sat.python import cp_model
from phase9_joint_q12_mip import in_tile


def solve(a,b,seconds,workers,extra=False):
    m=cp_model.CpModel(); S=[(i,j) for i,j in product(range(12),repeat=2) if in_tile(i,j,F(a,10),F(b,10))]
    p={u:m.new_bool_var(f'p{u}') for u in S}
    q={u:m.new_bool_var(f'q{u}') for u in product(range(12),repeat=2)}
    U=list(product(range(6),repeat=2)); tags=list(product(range(2),repeat=2))
    h={u:m.new_bool_var(f'h{u}') for u in U}
    lifts={u:[(u[0]+6*i,u[1]+6*j) for i,j in tags] for u in U}
    n={u:sum(q[y] for y in lifts[u]) for u in U}
    for u in U:
        for y in lifts[u]:m.add_implication(q[y],h[u])
    for x,z in combinations_with_replacement(S,2):
        i,j=x[0]+z[0],x[1]+z[1]
        if i%2==0 and j%2==0:m.add_bool_or([p[x].Not(),p[z].Not(),h[i//2%6,j//2%6].Not()])
    for i,j in product(range(4),repeat=2):
        G=[v for v in q if v[0]%4==i and v[1]%4==j]
        m.add(sum(q[v] for v in G)<=4)
        for g in combinations(G,3):
            if all(sum(x[k] for x in g)%12==3*(i,j)[k]%12 for k in (0,1)):
                m.add_bool_or([q[v].Not() for v in g])
    # A Z/4-line consists of a same-direction antipodal pair in each of two
    # Z/2^2 fibres. Conversely any such pairs combine into a Z/4-line.
    for u in U:
        for dx,dy in tags[1:]:
            v=((u[0]+3*dx)%6,(u[1]+3*dy)%6)
            if u>=v:continue
            which=m.new_bool_var(f'which{u},{v}');m.add(n[u]+n[v]<=6)
            for side,exception in [(u,which),(v,which.Not())]:
                for t in lifts[side]:
                    s=((t[0]+6*dx)%12,(t[1]+6*dy)%12)
                    if t<s:m.add_bool_or([q[t].Not(),q[s].Not(),exception])
    if extra:
        seen=set()
        for dx,dy in q:
            size=12//gcd(12,dx,dy)
            if size not in (6,12):continue
            for i,j in q:
                line=tuple(sorted(((i+k*dx)%12,(j+k*dy)%12) for k in range(size)))
                if line not in seen:
                    m.add(sum(q[x] for x in line)<=size//2+1);seen.add(line)
    # Translation by a common half-vector moves the densest quadrant to (0,0)
    # and preserves all Q rules, and all mixed exclusions since doubling kills it.
    counts=[sum(q[i+6*x,j+6*y] for i,j in U) for x,y in tags]
    for other in counts[1:]:m.add(counts[0]>=other)
    score=3*sum(p.values())+sum(q.values());m.maximize(score)
    for v in p.values():m.add_hint(v,1)
    for v in q.values():m.add_hint(v,0)
    solver=cp_model.CpSolver();solver.parameters.num_search_workers=workers
    solver.parameters.max_time_in_seconds=seconds
    status=solver.solve(m)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        print(a,b,solver.status_name(status),solver.best_objective_bound,flush=True);return
    P={x for x in p if solver.value(p[x])};Q={x for x in q if solver.value(q[x])}
    sums={((x[0]+y[0])%12,(x[1]+y[1])%12) for x in P for y in P}
    assert all((2*x%12,2*y%12) not in sums for x,y in Q)
    for dx,dy in q:
        order=12//gcd(12,dx,dy)
        if order in (3,4) or (extra and order in (6,12)):
            for i,j in Q:
                occ=sum(((i+k*dx)%12,(j+k*dy)%12) in Q for k in range(order))
                assert occ<=order//2+1
    remainder=set(Q)
    while remainder:
        doubled={((2*x)%12,(2*y)%12) for x,y in remainder}
        blocked={((x[0]+z[0])%12,(x[1]+z[1])%12) for x,z in combinations(remainder,2)}
        removable=doubled-blocked
        if not removable:break
        remainder={v for v in remainder if (2*v[0]%12,2*v[1]%12) not in removable}
    print('phase',a,b,'T',len(S),solver.status_name(status),'score',3*len(P)+len(Q),
          'upper',solver.best_objective_bound,'P',len(P),'Q',len(Q),'core',len(remainder),
          'time',round(solver.wall_time,2),flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--seconds',type=float,default=60)
    cli.add_argument('--workers',type=int,default=4);cli.add_argument('--extra-lines',action='store_true')
    cli.add_argument('--phase',type=int);opts=cli.parse_args()
    for i,(a,b) in enumerate([(1,2),(6,1),(4,8),(8,7)]):
        if opts.phase is None or opts.phase==i:solve(a,b,opts.seconds,opts.workers,opts.extra_lines)
