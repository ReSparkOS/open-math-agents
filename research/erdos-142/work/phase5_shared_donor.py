"""Enumerate all origin-phase double insertions with one shared old-site deletion."""
import argparse
from collections import Counter
from itertools import combinations, product
from phase5_three_sites import BASE, mask, points, peel, minimal_core, certify, check_core, exact_deletions


def run(brute):
    target = list(product(range(6,12),repeat=2))
    donors = {}
    counts = Counter()
    for p in target:
        site = mask([p])
        assert not BASE&site
        core = peel(BASE|site)[0]
        if not core:
            certify(BASE|site,False)
            counts["free"] += 1
            continue
        # Any single-site repair has to meet this explicit obstruction.
        small = minimal_core(core)
        check_core(small)
        hit = small&BASE
        possible = set()
        for d in points(hit):
            state=(BASE|site)^mask([d])
            rest=peel(state)[0]
            if not rest:
                possible.add(d)
                certify(state,False)
            else:
                check_core(minimal_core(rest))
        if brute:
            all_donors={d for d in points(BASE) if not peel((BASE|site)^mask([d]))[0]}
            assert all_donors==possible
        donors[p] = possible
        counts["one" if possible else "multiple"] += 1
    successes = []
    for p,r in combinations(donors,2):
        for d in sorted(donors[p]&donors[r]):
            counts["shared_candidates"] += 1
            state=(BASE|mask([p,r]))^mask([d])
            if not peel(state)[0]:
                evidence=certify(state,False)
                successes.append((p,r,d,evidence))
    print("single-site classes and candidate pair-donor triples",dict(counts))
    print("single-site donors",[(p,sorted(ds)) for p,ds in donors.items() if ds])
    print("successful pairs with their donor, height layers/cap/ordered rows",successes)
    print("distinct successes",len({(p,r) for p,r,d,e in successes}),
          "pair-donor triples",len(successes))
    singles=[p for p in donors if donors[p]]
    assert singles==[(8,11),(9,10),(10,10)]
    best=exact_deletions(mask(singles),3)
    assert len(best)==2 and all(d.bit_count()==3 for d in best)
    print("all three unit-cost sites together; all minimum deletion sets",
          [(list(points(d)),certify((BASE|mask(singles))^d,False)) for d in best])
    return donors,successes


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--brute",action="store_true",help="also try every one of the 166 old sites")
    run(parser.parse_args().brute)
