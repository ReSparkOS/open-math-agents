"""Numerical search over the shoulder domain checked in the accompanying referee.

The rational section bounds in phase22_beyond_half_referee.py certify a
specific point; the floating-point optimizer here does not certify optimality.
"""
from scipy.optimize import differential_evolution
from phase22_beyond_half_referee import limiting_area


def evaluate(parameters):
    d,L = parameters
    return -limiting_area(d,L)


if __name__ == "__main__":
    # In this box the cut roof lies below twice h and all geometric
    # hypotheses of the paper construction hold.
    fit = differential_evolution(evaluate,[(0.29,0.32),(0.575,0.635)],
                                 seed=142,popsize=8,tol=1e-8)
    print("sampled optimizer (d,L)",fit.x,"limiting area",-fit.fun)
    print("rational comparison",17/56,49/80,limiting_area(17/56,49/80))
