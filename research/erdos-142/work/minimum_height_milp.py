"""Check the smallest minimum caps by an independent integer linear program."""
import argparse
from itertools import combinations
from pathlib import Path
import json
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def check(record):
    residues = record["residues"]
    m = record["modulus"]
    size = len(residues)
    index = {x:i for i,x in enumerate(residues)}
    rows, cols, vals, rhs = [], [], [], []
    inv = pow(2,-1,m)
    for a,b in combinations(residues,2):
        c = (a+b)*inv % m
        if c in index:
            rows.extend([len(rhs)]*3)
            cols.extend([index[a],index[b],index[c]])
            vals.extend([-1,-1,2])
            rhs.append(-1)
    for i in range(size):
        rows.extend([len(rhs)]*2)
        cols.extend([i,size])
        vals.extend([1,-1])
        rhs.append(0)
    mat=coo_matrix((vals,(rows,cols)),shape=(len(rhs),size+1)).tocsc()
    model=milp(np.r_[np.zeros(size),1],integrality=np.ones(size+1),
               bounds=Bounds(0,record["height_cap"]),
               constraints=LinearConstraint(mat,-np.inf,rhs),
               options={"time_limit":25.0,"mip_rel_gap":0.0})
    return dict(modulus=m, status=int(model.status), optimal=bool(model.success),
                objective=model.fun, dual_bound=model.mip_dual_bound)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("files",nargs="+",type=Path)
    for file in p.parse_args().files:
        print(json.dumps(check(json.loads(file.read_text(encoding="utf-8-sig")))),flush=True)
