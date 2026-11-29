# An interior deletion cost for the three 00 sites in 0055

**PROVED ON PAPER, with exact COMPUTED certificate.** Let B be the
union of the open axis-parallel squares of radius 1/200 around
(25/84,41/88), (19/56,41/88), (8/21,14/33). These are Claude's
three sites at translated order 24. All three squares lie in the 00
quadrant. There is an explicit union G of 534 pairwise disjoint squares,
each of area 1/10000, strictly inside the published region, such that
every measurable admissible S satisfies

    area(S intersect B) <= area(G minus S).

Every point in G has ordinary level strictly between 2/3+1/48 and
17/12-1/24. G remains inside the published positive-epsilon construction
for 0 < epsilon <= 1/300. In particular, removing even the entire top
1/24 and bottom 1/48 of the ordinary levels cannot pay any of this
interior deletion cost. The four deleted top points in 0055 sit at
depth 13/462 from 17/12 and the fifth at depth 25/1848 above 2/3.
Thus none falls in G. This statement concerns continuum neighborhoods;
the additional constraints use order 36, which a translated order-24
sample need not see.

**Certificate and verification.** Place `phase3_0055_referee.py` and
`phase3_0055_core.json` together and run `python phase3_0055_referee.py`.
This independent checker only needs the Python standard library. The
optional generator `phase3_0055_core.py` also needs NumPy and
`phase3_patch_single.py`.

**Proof.** For each of the three squares B_i the certificate includes
rows (y,x,z) indexed by distinct integer vectors modulo 36, encoded by
36 times the first coordinate plus the second. Move all sites by the
same p in B_i, representing index w by p+w/36 in the torus. The
referee checks 2y=x+z modulo 36 and x distinct from z in every row.
It also checks that the doubled indices of the endpoints are doubled
indices of middles. Equality of doubled indices means the heights of
the two points are equal, by the repeated-endpoint constraints in both
directions. If every listed point is occupied, choose a listed middle
with maximum height. The strict inequality from its listed progression
then requires one of its endpoints to have greater height, which is
impossible. Thus if p is occupied, some listed w other than zero must
be missing. The referee proves all four corners of B_i+w/36 belong to
a common convex piece of the published trimmed construction. Integrate
this pointwise implication over p in B_i.

Set G to be the union of B_i+w/36 over the distinct nonzero indices
appearing in certificate i. There are 190, 169, 175 in the three lists.
At a fixed i the separation of the translates is at least 1/36 in
one coordinate. Between lists the separation is at least 1/72 in one
coordinate, as the centers differ by half mesh increments modulo 1/36.
Both exceed the diameter 1/100. Thus no area in G is counted twice,
and summing the three integrated inequalities gives the assertion.

**COMPUTED.** For an order-three progression through each of these centers
there are four possible directions up to sign. None has both its other
points in the original polygons. The larger section detects an obstruction
missed by all four order-three directions here.

[Independent verifier](../work/phase3_0055_referee.py) · [Certificate](../work/phase3_0055_core.json) · [Generator](../work/phase3_0055_core.py)
