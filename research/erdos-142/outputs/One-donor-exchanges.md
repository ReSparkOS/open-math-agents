# Why all 26 one-deletion trades disappear on small open patches

**COMPUTED.** Keep the translated 24-by-24 grid, phase (1/7,2/11), and EHPS trim ε = 1/10000. The 166 original sites leave 410 vacancies. Of these, 42 may be added immediately, 30 can be added after exactly one deletion, and 338 need at least two deletions. Among pairs of individually blocked sites whose individual repairs share a donor, there are 39 choices of pair and donor. Exactly 26 are feasible together. Each produces a net gain of one point. The checker verifies actual integer heights on every midpoint row of each success. The file of results includes every pair and donor. These finite heights give no asymptotic cap exponent.

**PROVED ON PAPER with COMPUTED certificates.** For each of those 26 exchanges, let B be the open torus square of sup-norm radius 1/10000 about the donor. Let U and V be the open squares of the same radius about the two proposed additions. Every measurable admissible planar set S retaining the published Tε outside B up to a null set has

    area(S ∩ (U ∪ V)) = 0.

Additional insertions elsewhere are allowed. Deletions outside B are a different problem.

**PROVED ON PAPER.** For a proposed insertion center p and donor d, choose a cyclic subgroup of odd order m with generator g/m. A certificate lists distinct nonzero k for which the square about p + kg/m is inside a single published polygon and misses B. Thus translating the pattern from its center p to any point of U (or V) keeps each of these old positions occupied, with at most a null exceptional set. At least (m+1)/2 old sites plus an insertion exceed the cyclic bound floor(m/2)+1. This covers 49 of the 52 insertion-donor incidences. The three remaining incidences repeat the same site (6,0) and donor (16,0). In the cyclic group of order 21 with direction (1,7), residues {0,5,7,9,10,12,13,15} form a core. Every listed residue is a midpoint of two distinct listed residues. At maximal height that is impossible. The seven nonzero residues pass the very same square and donor checks. [Cyclic bound in Lean](CircleHeightOptimum.lean)

**COMPUTED.** Three exchanges have both new centers more than one original grid step from the baseline. On each of those three, an independent 36-point core proves the larger exclusion radius 1/144. These three patterns pass order 24. All three pairs fail on the same physical points at order 48, and each individual insertion fails at order 72 even after deleting its donor. [Referee for these three exchanges](../work/phase6_seam_referee.py)

**COMPUTED.** To reproduce from the research directory, use the Python standard library. The independent slice calculation also checks which of the exchanges meet saturated lines of the limiting template.

```sh
python work/phase6_global_donor.py --brute
python work/phase6_odd_donor.py --max-order 87
python work/phase6_seam_referee.py
python work/phase6_saturated_slices.py
```

[Complete exchange list](../work/phase6_global_donor.out) · [Exact enumeration](../work/phase6_global_donor.py) · [Cyclic certificate checker](../work/phase6_odd_donor.py)
