"""Compare the same infeasibility query with/without a quadratic coordinate box."""
from time import perf_counter
from statistics import median
import z3
from phase40_unbounded_midpoints import model


if __name__=="__main__":
    for m,target in [(6,7),(7,9),(8,11)]:
        times={None:[],288*m*m:[]}
        for seed in (0,1,2):
            for width in (tuple(times) if seed%2==0 else tuple(reversed(times))):
                solver,a,edges=model(m)
                solver.set(random_seed=seed)
                if width:
                    solver.add(a[-1] < width)
                solver.add(z3.PbGe([(edge,1) for edge in edges],target))
                begin=perf_counter()
                assert solver.check()==z3.unsat
                times[width].append(perf_counter()-begin)
        print(f"m={m}, excluded pairs={target}, median of 3 runs in seconds: "
              f"unbounded={median(times[None]):.4f}, quadratic box={median(times[288*m*m]):.4f}",flush=True)

