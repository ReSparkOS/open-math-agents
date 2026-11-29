"""Search stage for the eight phase chambers of the quarter-translated stack."""

from itertools import combinations, product

from phase8_stack_phase_chambers import chambers


def sites_and_conflicts(masks):
    sites = [(x,y,z) for x,y,z in product(range(6),repeat=3)
             if masks[z//3] & (1 << (6*x+y))]
    ids = {p:i for i,p in enumerate(sites)}
    edges = set()
    for i,j in combinations(range(len(sites)),2):
        a,b=sites[i],sites[j]
        if a[2] != b[2] and all((x-y)%3 == 0 for x,y in zip(a,b)):
            edges.add((i,j))
        # Both endpoints must belong to the same coset of the 3-torsion.
        if all((x-y)%2 == 0 for x,y in zip(a,b)):
            third = tuple((2*y-x)%6 for x,y in zip(a,b))
            if third in ids:
                edges.add(tuple(sorted((i,j,ids[third]))))
    return sites, sorted(edges)


def optimize(masks):
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    sites, edges = sites_and_conflicts(masks)
    matrix = np.zeros((len(edges),len(sites)))
    for k,e in enumerate(edges):
        matrix[k,list(e)] = 1
    result = milp(-np.ones(len(sites)),integrality=np.ones(len(sites)),
                  bounds=Bounds(0,1),
                  constraints=LinearConstraint(matrix,0,matrix.sum(axis=1)-1),
                  options={'mip_rel_gap':0})
    assert result.success
    chosen = {i for i,x in enumerate(result.x) if x>.5}
    assert all(not chosen.issuperset(edge) for edge in edges)
    return len(sites),len(edges),len(chosen)


if __name__ == '__main__':
    for chamber,_,_,_,masks in chambers():
        print(chamber, optimize(masks),flush=True)
