"""Exact interval, balanced residue, or unshifted three-layer maxima using CaDiCaL.

Run with an installed cadical executable. Each new side needs one decision:
restriction to the preceding side deletes at most one point from each fiber.
Return code 10 supplies a directly checked witness and 20 proves infeasibility
for the generated CNF. A solver timeout stops the sequence at its last exact term.
"""
import argparse
import itertools
import json
import subprocess


def forbidden(side, model):
    if model in ("interval", "carry"):
        size = side if model == "interval" else 3*side
        return [(a+1, a+h+1, a+2*h+1) for h in range(1, (size+1)//2)
                for a in range(size-2*h)]
    triples = set()
    for label in range(3):
        for h in range(1, (side+1)//2):
            for a in range(side-2*h):
                triples.add(tuple(3*(a+j*h)+label+1 for j in range(3)))
    for x in range(side):
        for z in range(x, side):
            if (x+z)%2:
                continue
            y = (x+z)//2
            for labels in itertools.permutations(range(3)):
                triples.add(tuple(sorted(3*p+c+1 for p,c in zip((x,y,z), labels))))
    return sorted(triples)


def threshold_model(side, threshold, model):
    groups = 1 if model == "interval" else 3
    size = side * groups
    clauses = [tuple(-i for i in triple) for triple in forbidden(side, model)]
    true = size+1
    variables = true
    clauses.append((true,))
    for group in range(groups):
        # prev[j] says at least j of the processed sites of this group are present.
        prev = [true]+[-true]*threshold
        for site in range(1+group, size+1, groups):
            current = [true]
            for j in range(1, threshold+1):
                variables += 1
                out, old, lower = variables, prev[j], prev[j-1]
                # out iff old or (site and lower).
                clauses.extend([(-old, out), (-site,-lower,out),
                                (-out,old,site), (-out,old,lower)])
                current.append(out)
            prev = current
        clauses.append((prev[threshold],))
    data = [f"p cnf {variables} {len(clauses)}"]
    data.extend(" ".join(map(str, row))+" 0" for row in clauses)
    return ("\n".join(data)+"\n").encode()


def verify(side, target, model, witness):
    groups = 1 if model == "interval" else 3
    assert all(0 <= p < groups*side for p in witness)
    assert min(sum(p%groups == i for p in witness) for i in range(groups)) >= target
    if model in ("carry", "interval"):
        assert all(2*b-a not in witness for a in witness for b in witness if a != b)
    else:
        layers = [{p//3 for p in witness if p%3 == i} for i in range(3)]
        for layer in layers:
            assert all(2*b-a not in layer for a in layer for b in layer if a != b)
        for a,b,c in itertools.permutations(layers):
            assert all(2*y-x not in c for x in a for y in b)


def step(solver, side, target, model, seconds):
    run = subprocess.run([solver,"-q","-t",str(seconds)], input=threshold_model(side,target,model),
                         stdout=subprocess.PIPE, check=False)
    if run.returncode == 20:
        return None
    if run.returncode != 10:
        raise RuntimeError(f"solver stopped at L={side}, threshold={target}, status={run.returncode}")
    n = side if model == "interval" else 3*side
    witness = {int(v)-1 for line in run.stdout.decode().splitlines() if line.startswith("v ")
               for v in line.split()[1:] if 0 < int(v) <= n}
    verify(side,target,model,witness)
    return witness


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", choices=["interval","carry","unshifted"])
    parser.add_argument("side", type=int)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--seconds", type=int, default=60)
    args = parser.parse_args()
    size = 0
    witness = set()
    for side in range(1, args.side+1):
        new = step(args.solver,side,size+1,args.model,args.seconds)
        if new is not None:
            size, witness = size+1, new
        verify(side,size,args.model,witness)
        print(json.dumps({"L":side, "maximum":size, "witness":sorted(witness)}), flush=True)
