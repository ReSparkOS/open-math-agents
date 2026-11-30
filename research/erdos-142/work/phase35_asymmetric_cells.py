"""Continuum-safe two-square masks. Only the optional search uses SciPy/HiGHS."""
import argparse
import itertools
from fractions import Fraction as F


def one_axis(m, i, j, k, pole):
    """Exact mixed infimum times 2m^2 on open grid intervals, or None.

    Physical base coordinates normalized to unit size; f(t)=(t-pole)^2.
    """
    vals = []
    for sign in (-1,1):
        lo = max(i+j,2*k-sign*m)
        hi = min(i+j+2,2*k+2-sign*m)
        if lo >= hi:
            continue
        s = hi if sign == 1 else lo
        dlo = max(2*i-s,s-2*j-2)
        dhi = min(2*i+2-s,s-2*j)
        nearest = max(dlo,-dhi,0)
        vals.append(nearest**2 - 2*sign*m*(s-2*m*pole) - m*m)
    return min(vals) if vals else None


def bad_rows(m, pole, ratio=F(1)):
    axes = []
    for t in pole:
        axes.append({(i,j): [(k,z) for k in range(m)
                              if (z:=one_axis(m,i,j,k,t)) is not None]
                     for i in range(m) for j in range(m)})
    faces = set()
    sites = list(itertools.product(range(m),repeat=2))
    for ix,(i,x) in enumerate(sites):
        for jx,(j,y) in enumerate(sites):
            for (k,g),(l,h) in itertools.product(axes[0][i,j],axes[1][x,y]):
                if g+ratio*h < 0:
                    u = k*m+l
                    for mid in (u,u+m*m):
                        faces.add(tuple(sorted({ix,jx+m*m,mid})))
    return sorted(faces)


def check(m, faces, selected):
    assert all(any(x not in selected for x in face) for face in faces)
    n = m*m
    return tuple(sum(1<<(x% n) for x in selected if x//n == tag) for tag in (0,1))


def search(m, pole, seconds, ratio):
    from scipy.optimize import milp, Bounds, LinearConstraint
    from scipy.sparse import coo_array
    import numpy as np
    fs = bad_rows(m,pole,ratio)
    n = m*m
    row = []; col = []; val = []; rhs = []
    for s,face in enumerate(fs):
        for x in face:
            row.append(s); col.append(x); val.append(1)
        rhs.append(len(face)-1)
    for x in range(2*n):
        row.append(len(fs)); col.append(x); val.append(1 if x>=n else -1)
    rhs.append(0)
    mat=coo_array((val,(row,col)),shape=(len(rhs),2*n)).tocsc()
    ans=milp(-np.ones(2*n),integrality=np.ones(2*n),bounds=Bounds(0,1),
             constraints=LinearConstraint(mat,-np.inf,rhs),
             options={'time_limit':seconds, 'mip_rel_gap':0})
    chosen = set(range(n)) if ans.x is None else {i for i,w in enumerate(ans.x) if w>.5}
    masks=check(m,fs,chosen)
    print(f'm={m} poles={pole} relative_y_weight={ratio} constraints={len(fs)} selected={len(chosen)} '
          f'area={F(len(chosen),4*n)} masks={tuple(map(hex,masks))} '
          f'solver_upper={-ans.mip_dual_bound if ans.mip_dual_bound is not None else None} '
          f'solver_status={ans.status}',flush=True)


if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('m',type=int,nargs='+')
    ap.add_argument('--pole',nargs=2,default=['1/2','1/2'])
    ap.add_argument('--ratio',type=F,default=F(1))
    ap.add_argument('--seconds',type=int,default=5)
    args=ap.parse_args()
    for m in args.m:
        search(m,tuple(map(F,args.pole)),args.seconds,args.ratio)

