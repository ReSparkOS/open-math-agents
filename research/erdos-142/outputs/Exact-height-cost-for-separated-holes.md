# Exact height cost for regularly or irregularly separated deletions

**PROVED ON PAPER.** Let q≥4 and K≥1 be integers. Delete all multiples of q from the integer interval [−qK,qK]. On the retained set B, require

    h(x−d)+h(x+d)−2h(x) ≥ 1

whenever d≥1 and all three points belong to B. The minimum oscillation max h−min h over integer-valued heights, and also over real-valued heights, is exactly

    (q−3)K(qK−2)/2.

Writing D=2(qK−1) for the retained diameter, the same formula is (1−3/q)(D²−4)/8. Thus sparse periodic deletions reduce the leading quadratic cost by a factor 1−3/q. The formula permits q to vary with K. A construction with such digits retains a quadratic height exponent even when the period grows.

## A sharp integer height

**PROVED ON PAPER.** For x∈ℤ write r for its least nonnegative residue modulo q. Use the even function

    h(x) = ((q−3)x² + 3r(r−q))/(2q).

Its first difference h(x+1)−h(x) equals x−1−3⌊x/q⌋. Hence h is integer-valued. Its unit-step second difference is 1 at occupied residues and −2 at holes. Summing these second differences against the usual triangular kernel gives, for every d≥1,

    h(x−d)+h(x+d)−2h(x) = d²−3 S,
    S = Σ_{z∈qℤ} max(0,d−|x−z|).

To bound S, count ordered pairs of integers in [1,d] whose difference is congruent to x modulo q. With d=kq+s, 0≤s<q, the count is qk²+2ks plus the number of common residues of a length-s consecutive arc and its translate by x. Since occupied x is nonzero modulo q, this last number is at most s−1 when s>0: a nonempty proper consecutive arc has a unique starting point. For s>0 the second difference is at least

    q(q−3)k² + 2ks(q−3) + s²−3s+3 ≥ 1.

For s=0 it is q(q−3)k²≥1. This even proves the bound without requiring the two endpoints to be occupied.

**PROVED ON PAPER.** Each occupied point except the two extreme points has an occupied symmetric step where h pays exactly 1. Take d=1 when both neighbours are occupied. When a neighbouring site is a hole, take d=2; only that hole contributes, with weight 1, and the adjacent holes are at distance at least four from it. The two resulting endpoints are inside the interval for every nonextreme occupied centre. For any other admissible height g, the rightmost maximizer of g−h lies at an extreme point, since the tight step would otherwise force the right neighbour on that step to attain the same maximum. Both extreme points have equal h-value. Applying the conclusion at a minimizer of h gives osc g≥h(qK−1)−min h. The first-difference formula gives min h=−1 and max h=h(qK−1), proving exact optimality.

At q=3 each progression in B stays in a single residue class, since otherwise one of its three residues would be zero. Each occupied residue forms a path of 2K sites and the two paths are independent. The centered integer quadratic (i−K+1)(i−K)/2 on i=0,…,2K−1 has oscillation K(K−1)/2. Its unit-step rows are tight and its endpoint values agree, so the same maximum argument proves this span is optimal.

## Irregular gaps

**PROVED ON PAPER.** Let H⊂ℤ be finite, with distances between successive holes at least four. Then the integer function

    F(x) = x(x−1)/2 − 3 Σ_{z∈H} max(0,x−z)

is a valid unit-gap height on ℤ∖H. Its second difference at distance d again equals d²−3Σ max(0,d−|x−z|). To see that this is at least one at each x∉H, let l and r be the distances to the nearest holes to its left and right, with infinity allowed. Choose an integer a∈{1,2,3} with a≤l and 4−a≤r; this exists by the separation and l,r≥1. The jth hole on the left is at distance at least a+4(j−1); the jth on the right is at distance at least 4−a+4(j−1). Moving the holes inward to these locations only increases the triangular sum. The resulting full arithmetic progression of holes has period four, covered by the preceding calculation.

For an exact finite statement suppose H⊂{3,…,M−3}. Let L_F be the affine function equal to F at 0 and M. On {0,…,M}∖H the minimum oscillation for **real-valued** admissible heights is

    max_{x∉H, 0≤x≤M} (L_F(x)−F(x)).

Indeed F−L_F has zero boundary values and unit gain on one distance-1 or distance-2 row at every interior occupied point. It is therefore nonpositive by the maximum argument. For any admissible g, subtract the affine interpolant of g−F from g−F. Its maximum is attained on the boundary and its boundary values are zero. Hence g(x)≤L_g(x)+F(x)−L_F(x), which gives the matching lower bound. The affine adjustment can be nonintegral for irregular holes; the preceding periodic result attains its bound with integer values.

**COMPUTED.** The [standard-library verifier](../work/phase17_height_gadgets.py) checks every occupied midpoint row and a matching tight row at every interior site in 1,247 irregular masks and 133 periodic masks. For K=3 it obtains sharp integer spans 15, 39, 114 and 294 for q=4,5,7 and 10 respectively.

    python work/phase17_height_gadgets.py

**LEAN-CHECKED.** The companion [local potential theorem](DenseIntervalPotential.lean) proves a complementary inequality: for arbitrary holes, the potential's second difference is at most one at the first available symmetric step. That statement uses a twice-scaled integer potential; the two versions differ only by normalization and an affine function. The sharp separated-hole formulas above are paper proofs. Neither result alone gives the true asymptotic of the integer Roth number.
