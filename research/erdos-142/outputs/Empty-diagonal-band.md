# Adding area in the empty diagonal band

**PROVED ON PAPER + COMPUTED.** Let T be the limiting EHPS polygons
implemented by `membership` in `phase3_patch_single.py`, with boundary
conventions immaterial. Let D be the torus band 5/12 < (a+b mod 1) < 2/3.
For any measurable admissible S containing T up to a null set,
S intersected with D is contained, up to a null set, in

    a < 1/2,  b < 1/6,  a+b > 2/3 - 1/60.

This triangle has area 1/7200. Lifts added simultaneously anywhere in the
torus cannot invalidate an obstruction already present in a subset.

**PROVED ON PAPER.** For 1/2 < a < 2/3 the vertical T section is
(2/3-a,7/6-a). For 2/3 < a < 11/12 it is (0,1/2), up to null
sets. For 1/6 < b < 5/12 the horizontal T section is (1/2,1).
Each has length 1/2 and leaves zero capacity for further positive
measure in its line by C1. Fubini eliminates the corresponding strips.

**COMPUTED.** Run `python phase3_steps_empty_band.py 12 24 36 48 60`
from the work directory beside `phase3_patch_single.py`. At each tested q, take the translate
of the order-q-by-q subgroup through the candidate p. Retain all
published points of that translate and insert p. Split every unit
mesh square into four triangles by r+t=1 and 2r+t=1,2 in local
coordinates. All point memberships and band/strip tests are constant
throughout each triangle because all boundary intercepts lie on the
mesh. For an infeasible insertion, repeated deletion of base classes
which are not midpoints of a distinct-endpoint progression terminates
in a nonempty core. A maximum-height base class in that core contradicts
its midpoint inequality. Repeated-endpoint inequalities tie all
occupied lifts of each class. The only chambers not ruled out are the
upper-right half of the square immediately southwest of (1/2,1/6), at
each separate order tested. These chambers are allowed by this necessary
test; no admissible insertion in them has been constructed.

**PROVED ON PAPER.** Quantitative allowance for exterior deletions:
write delta = area(T minus S). For each tested q,

    area(S intersect D) <= 1/(2q^2) + (2 + q^2/4) delta.

Vertical and horizontal saturated strips can admit additional area
at most delta each, by integrating C1 along their lines. On the
remaining rejected triangles every p in S must have a missing T point
in its translated subgroup, since the complete T section with p is
infeasible. Integrate over translations. Every q-grid translate
contains exactly q^2/4 points of D off boundaries, since q is divisible
by 12. On every translate the number of rejected additions is at most
(q^2/4) times its number of missing T points. Averaging gives the
displayed inequality. In particular it applies to a frozen positive-
epsilon exterior with delta = area(T minus T_epsilon).

**IDEA.** The identical two surviving triangles at the five tested
orders predict zero capacity in D at zero deletion cost. A uniform
proof that excludes points arbitrarily close to (1/2,1/6) is open.

[Reproduction script](../work/phase3_steps_empty_band.py) · [Finite midpoint checker](../work/phase3_patch_single.py)
