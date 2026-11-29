"""Exact order-24 cost of forcing all three 0062 interior one-deletion sites.

Standard library only. Adjacent files: phase5_three_sites.py and
phase6_three_interior_cuts.json. Each of the five disjoint old-site cores
forces a different deletion. No choice of one site from each of them hits
all eleven additional cores listed in the JSON certificate.
The optional --exhaustive check re-runs a separate full budget-5 search.
"""
from argparse import ArgumentParser
from itertools import product
import json
from pathlib import Path
from phase5_three_sites import BASE,certify,check_core,exact_deletions,mask,peel,points

ADDED=((2,23),(9,10),(22,21))
DELETED=((12,13),(13,8),(13,10),(18,1),(20,1),(22,1))
CORES=(
    ((7,22),(8,20),(9,10),(10,18),(11,18),(12,10),(13,8),(14,2),(14,10),(16,1),
     (16,10),(17,6),(17,7),(19,9),(19,11),(21,6),(21,9),(21,10),(22,2),(22,8),
     (22,21),(23,3),(23,6),(23,9)),
    ((2,23),(12,13),(14,11),(16,9),(18,7),(22,3)),
    ((10,20),(10,22),(22,1),(22,5),(22,9),(22,11),(22,21)),
    ((7,23),(8,22),(9,10),(9,21),(9,22),(11,17),(11,22),(12,5),(12,15),(13,7),
     (13,9),(13,10),(13,11),(13,13),(14,9),(15,4),(15,7),(15,12),(16,0),(16,8),
     (18,9),(19,5),(20,8),(20,10),(21,7),(22,6),(22,7),(22,10),(23,10)),
    ((8,23),(9,10),(9,23),(10,21),(11,19),(13,4),(14,5),(14,13),(15,11),(16,11),
     (17,11),(18,1),(18,5),(18,11),(20,1),(20,11),(22,21)))


def solve(exhaustive):
    add=mask(ADDED)
    whole=BASE|add
    drop=mask(DELETED)
    assert add&BASE==0 and drop&BASE==drop and drop.bit_count()==6
    assert all(not core_mask&~whole for core_mask in map(mask,CORES))
    old_used=0
    for coords in CORES:
        core=mask(coords)
        assert core&BASE and not core&BASE&old_used
        check_core(core)
        old_used|=core&BASE
    print("five old-site-disjoint verified midpoint cores, sizes",list(map(len,CORES)))
    extra=json.loads(Path(__file__).with_name("phase6_three_interior_cuts.json").read_text())
    assert len(extra)==11
    hits=[]
    for coords in extra:
        core=mask(coords)
        assert core and core&~whole==0 and core&BASE
        check_core(core)
        hits.append(core&BASE)
    available=[[mask([p]) for p in points(mask(c)&BASE)] for c in CORES]
    screened=0
    for chosen in product(*available):
        drop5=sum(chosen)
        assert not all(drop5&k for k in hits)
        screened+=1
    assert screened==277200
    print("no five-deletion repair:",screened,"transversals of the five cores, zero hit all eleven further cores")
    height=certify(whole^drop,False)
    assert height==(27,2541865828329,7141)
    print("verified six deleted sites",DELETED,"height layers / cap / ordered midpoint rows",height)
    free=((0,0),(11,13))
    donor=mask([(13,11)])
    assert donor&BASE and not mask(free)&BASE
    for new in free:
        certify(BASE|mask([new]),False)
    together=BASE|mask(free)
    check_core(peel(together)[0])
    assert peel(together)[0]
    free_height=certify(together^donor,False)
    assert free_height[2]==7577
    print("both free individually, blocked together, repaired by (13,11):",
          free,free_height)
    if exhaustive:
        try:
            exact_deletions(add,5)
        except ValueError as error:
            assert str(error)=="No solution within supplied bound"
        else:
            raise AssertionError("a repair costs at most 5")
        print("exhaustive lower bound verified: no repair at any cost from zero through five")


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--exhaustive",action="store_true")
    solve(parser.parse_args().exhaustive)
