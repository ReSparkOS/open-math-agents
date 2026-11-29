"""Independent q=12 two-layer integer program; OR-Tools CP-SAT required."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from ortools.sat.python import cp_model


def in_tile(i,j,u,v):
    x,y=F(i+u,12),F(j+v,12); s=x+y
    return ((x>F(1,2) and F(2,3)<s<F(7,6)) or
            (F(7,6)<s<F(17,12) and ((x>F(1,2)>y) or
             (x<F(1,2)<y and x+s>F(3,2)))))


def solve(u,v):
    m=cp_model.CpModel()
    sites=[(i,j) for i,j in product(range(12),repeat=2) if in_tile(i,j,u,v)]
    p={s:m.new_bool_var(f'p{s}') for s in sites}
    # The four cosets mod 4 with the same coordinate parities see identical
    # restrictions after the midpoint is projected mod 6. Copy the best
    # independent choice to all four cosets, which preserves the objective.
    q={s:m.new_bool_var(f'q{s}') for s in product(range(6),repeat=2)}
    for x,z in combinations_with_replacement(sites,2):
        sx,sy=x[0]+z[0],x[1]+z[1]
        if sx%2 or sy%2: continue
        mid=(sx//2%6,sy//2%6)
        m.add_bool_or([p[x].Not(),p[z].Not(),q[mid].Not()])
    for i,j in product(range(2),repeat=2):
        group=[(x,y) for x,y in q if x%2==i and y%2==j]
        m.add(sum(q[y] for y in group)<=4)
        for tri in combinations(group,3):
            # The Latin-square coordinate sum identifies the order-three lines.
            if all(sum(x[l] for x in tri)%6==3*(i,j)[l] for l in (0,1)):
                m.add_bool_or([q[x].Not() for x in tri])
    m.maximize(3*sum(p.values())+4*sum(q.values()))
    s=cp_model.CpSolver(); s.parameters.num_search_workers=4
    status=s.solve(m)
    P={x for x in p if s.value(p[x])}
    Q={(i,j) for i,j in product(range(12),repeat=2) if s.value(q[i%6,j%6])}
    sums={((x[0]+z[0])%12,(x[1]+z[1])%12) for x in P for z in P}
    assert all((2*x%12,2*y%12) not in sums for x,y in Q)
    for i,j in product(range(4),repeat=2):
        site=[(x,y) for x,y in Q if x%4==i and y%4==j]
        assert len(site)<=4
        for tri in combinations(site,3):
            assert any(sum(x[l] for x in tri)%12!=3*(i,j)[l]%12 for l in (0,1))
    val=3*len(P)+len(Q)
    assert status==cp_model.OPTIMAL and val==s.best_objective_bound
    print(u,v,'|T|',len(sites),'optimum',val,'|P|,|Q|',len(P),len(Q),'s',round(s.wall_time,2),flush=True)
    return val


if __name__=='__main__':
    for a,b in [(1,2),(6,1),(4,8),(8,7)]: solve(F(a,10),F(b,10))
