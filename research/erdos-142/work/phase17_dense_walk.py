"""Check the hole potential, the stopping rule, and exact rational expected lifetimes."""

from fractions import Fraction as Q
from itertools import combinations


def nearest_policy(m, selected):
    return {x: next((d for d in range(1, min(x,m-1-x)+1)
                     if x-d in selected and x+d in selected), 0) for x in selected}


def certificate(m, selected):
    holes = set(range(m))-selected
    k = len(holes)
    center = min(selected, key=lambda x: (abs(2*x-m+1), x))
    assert abs(2*center-m+1) <= k+1
    policy = nearest_policy(m, selected)
    # Twice the auxiliary potential is integral.
    phi = {x: (x-center)**2-3*sum(abs(x-z) for z in holes) for x in selected}
    for x,d in policy.items():
        if d:
            assert all(x-j in holes or x+j in holes for j in range(1,d))
            assert phi[x-d]+phi[x+d]-2*phi[x] <= 2
        else:
            assert min(x,m-1-x) <= k
    terminals = {x for x in selected if not policy[x]}
    exact_gap = Q(min(phi[z] for z in terminals)-phi[center], 2)
    formula = Q((m-2-3*k)*(m-2-9*k),8) if m >= 2+9*k else Q(0)
    assert max(0,exact_gap) >= formula
    return center, policy, max(0,exact_gap), formula


def expected_time(policy):
    """Solve the fair-jump absorbing chain by exact rational elimination."""
    live = sorted(x for x,d in policy.items() if d)
    index = {x:j for j,x in enumerate(live)}
    rows = [[Q(0) for _ in range(len(live)+1)] for x in live]
    for x in live:
        j, d = index[x], policy[x]
        rows[j][j] = rows[j][-1] = Q(2)
        for endpoint in (x-d,x+d):
            if endpoint in index:
                rows[j][index[endpoint]] -= 1
    for j in range(len(live)):
        pivot = next(i for i in range(j,len(live)) if rows[i][j])
        rows[j],rows[pivot] = rows[pivot],rows[j]
        scale = rows[j][j]
        rows[j] = [x/scale for x in rows[j]]
        for i in range(len(live)):
            if i != j and rows[i][j]:
                scale = rows[i][j]
                rows[i] = [x-scale*y for x,y in zip(rows[i],rows[j])]
    times = {x: rows[index[x]][-1] if x in index else Q(0) for x in policy}
    assert all(2*times[x] == 2+times[x-d]+times[x+d] if d else times[x]==0
               for x,d in policy.items())
    return times


if __name__ == "__main__":
    masks = 0
    for m in range(1,13):
        for n in range(1,m+1):
            for occupied in combinations(range(m),n):
                certificate(m,set(occupied))
                masks += 1
    print(f"all_nonempty_masks length=1..12 tested={masks}")
    for m, holes in ((21,set()),(41,{8,9,17}),(79,{13,14,15,26,37,51})):
        selected = set(range(m))-holes
        x, policy, gap, formula = certificate(m,selected)
        times = expected_time(policy)
        assert times[x] >= 2*gap >= 2*formula
        if not holes:
            assert all(t==y*(m-1-y) for y,t in times.items())
        print(f"m={m} holes={sorted(holes)} center={x} "
              f"expected_steps={times[x]} potential_gap={gap} universal_cap_bound={formula}")
