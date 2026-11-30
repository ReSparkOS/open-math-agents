"""Exact two-direction cases left by the coefficient-separation argument."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd


def discrepancies(values):
    return {x+z-2*y for x in values for y in values for z in values}


def three_free(values):
    return all(2*y-x not in values for x,y in combinations(sorted(values),2))


def small_cases():
    cases = []
    for b in range(2,7):
        for a in range(1,b):
            if gcd(a,b)>1:
                continue
            square={0,a,b,a+b}
            if not three_free(square):
                continue
            span=discrepancies(square)
            candidates=[x for x in range(1,a+b+1) if x in span and 2*x in span]
            viable=0
            for chosen in combinations(candidates,4):
                U={0,*chosen}
                if three_free(U) and discrepancies(U)<=span:
                    viable+=1
            assert viable==0
            cases.append((a,b,len(candidates),viable))
    return cases


if __name__=="__main__":
    cases=small_cases()
    for a,b,m,w in cases:
        print(a,b,'positive candidates',m,'successful five-site alphabets',w)
    print(len(cases),'primitive small pairs. Large-pair coefficient uniqueness is proved in the note.')

