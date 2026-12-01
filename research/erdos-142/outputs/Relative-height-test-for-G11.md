# An exact height-extension test and a strip large enough for G11

The independently rebuilt G10 coefficient is **2.639735833346**. Claude's G11 target is a certified coefficient below **2.6397324**. The strip below has enough area for that target. Existence of its bounded height is open.

## The proposed strip

**COMPUTED with exact rational inequalities.** Write $W$ for the finite G10 witness, $q=(3/10,83/160)$ in physical coordinates, and $L(x)=83/160-(5/8)(x-3/10)$. Take

$$ A=\{(x,y):37/125<x<38/125,\ |y-L(x)|<1/8000\}. $$

The area is $1/500000$. The strip and its closed sup-norm collar of radius $1/10000$ miss $W$. The half-period twins $(x,y-1/2)$ of the entire strip lie in the first outer trapezoid of $W$. The [geometry checker](seam_extension_window.py) proves these inclusions by evaluating linear functions at the two ends of each intersecting horizontal interval. The six curved inner sectors and the triangular cells start strictly to the right. Adding the strip would raise the area floor to $0.29894631539$, corresponding to coefficient approximately $2.639728520559$. This coefficient is conditional.

## What the height must do

**LEAN-CHECKED.** Assume a bounded height on $W$ satisfies the squared-chord inequality on every modular midpoint row. Suppose the vertical half-period twin of every point of $A$ is in $W$, and squared distances between mixed endpoints are between positive $\delta$ and finite $C$. A bounded height on $W\cup A$ exists if and only if there is a bounded score $F$ with

$$F(a)+F(b)-2F(m)\ \ge\ \boldsymbol{1}_{\text{exactly one of }a,b\text{ belongs to }A}$$

on every modular midpoint row $(a,m,b)$ of the union. The conclusion allows every height on $W$ to change. For this strip one may take $\delta=10^{-8}$ and $C=2$. [Lean theorem bounded_extension_iff](SeamRelativeHeight.lean)

For necessity divide a normalized admissible height by $\delta$. For sufficiency let $0\le h\le B$ be the old height and send each new point to its old twin by $\pi$, fixing the old points. On a pure row the three projections are still a modular row with the same chord cost. On a mixed row the loss from $h\circ\pi$ is at most $2B$. Thus $h\circ\pi+(C+2B)F$ works. This removes all old squared-chord costs from the search while preserving the continuum existence question.

## Exact finite tests

**COMPUTED, with rational optimality certificates.** Intersect the witness with the translated square grid modulo one, consisting of all points $q+(i/n,j/n)$ with $0\le i,j<n$. The first two data columns give the least height range for the original squared-chord condition. The third charges one on mixed rows and zero on pure rows. The fourth uses five translated grids together, with offsets $(0,0)$, $\pm(1/320,-1/512)$ and $\pm(0,1/16000)$ from the first grid origin. It admits every sampled point of the proposed strip. Physical ranges below are rounded. The relative entries are exact.

| $n$ | Old physical range | With $q$ | Relative range, $q$ | Relative range, five grids on strip |
|---:|---:|---:|---:|---:|
| 8 | 1.093750 | 1.236607 | 1 | 1 |
| 16 | 7.912500 | 13.414063 | 1 | 1 |
| 32 | 312.477214 | 349.399412 | 8/3 | 8/3 |
| 48 | 5880.116663 | 24692.226226 | 12 | 12 |
| 64 | 15420.984173 | 15420.984173 | 192/29 | — |
| 96 | 3296690.457780 | 6949076.265082 | 20 | — |

At side 64 the physical optima agree exactly at $152352415033/9879552$, although the relative range is strictly positive. The original tile already costs millions of height units on side 96. Large absolute ranges alone cannot diagnose this extension. The 48 and 64 grids are not nested.

**LEAN-CHECKED principle, COMPUTED instances.** Repeated-endpoint rows identify points with equal doubles. Reverse the height and normalize its minimum to zero. The stored vector $v$ satisfies $2v_m\ge v_a+v_b+c$ on every row. From each positive component, tight rows give a path through endpoints to a zero. For any other feasible nonnegative vector $u$, a positive maximum of $v-u$ would propagate along that path to a zero, a contradiction. Thus $v$ is componentwise least and gives the exact optimum. [Lean optimality principle](SeamFiniteRange.lean) · [Rational certificates](seam_height_range_certificates.json)

Run the [finite verifier](seam_height_range.py) with the certificate JSON as its sole argument. Run the [midpoint referee](seam_range_midpoint_referee.py) without arguments for a second enumeration of the singleton rows. Both checks use standard Python. The discovery options are separate and use HiGHS, NumPy and Z3, with SciPy for the positive-cost policy solver.

## Why the limiting test decides existence

**PROVED ON PAPER.** Use the open version of $W$ obtained by removing the right edges of its six half-open curved sectors, leaving all open components intact. This preserves area. For the grids in the table the six exceptional abscissae are absent: the denominator of each right edge minus $3/10$ is divisible by 5. Let $D_j$ be the grids with $n=n_0 2^j$ for any fixed positive even $n_0$. For the open strip $A$, or for the single point $q$, the supremum of the relative optima on these grids equals the minimum bounded continuum range if finite. An unbounded supremum rules out a bounded continuum score. For arbitrary $n_0$ one should sample the open version of $W$.

To prove the finite-supremum direction, put $K=\sup_j K_j$. Choose finite optimal scores in $[0,K]$. By a diagonal subsequence these converge pointwise on the countable union of the grids within the set. Every row among these points occurs at a finite stage and passes to the limit. In each open component the score is locally midpoint convex on the dense dyadic coset. It extends continuously there. Indeed, if the ball of radius $2r$ around $x$ is inside the component, take nearby grid points $u,v$ in its radius-$r$ ball. Extrapolate from $u$ along $v-u$ to $u+2^k(v-u)$ with maximal $2^k\|v-u\|_\infty\le r$. Iterating the midpoint inequality bounds $F(v)-F(u)$ by $K/2^k\le 2K\|v-u\|_\infty/r$. Interchange $u,v$ for the other direction.

For three interior row points, approximate one endpoint and the midpoint on the coset and obtain the second endpoint from the row identity with its original integer carry. Openness preserves the endpoint types, so the unit or zero cost passes to the limit. For an isolated added $q$, hold it fixed whenever it is an endpoint or midpoint. If both endpoints are $q$, all possible midpoints are half-period translates of $q$ and already on the first grid. If $q$ is simultaneously an endpoint and midpoint, the other endpoint equals $q$ in the unit square. This covers the remaining rows. Restricting any continuum score gives the reverse inequality. No rate of convergence follows.

## Handoff

**IDEA.** Test for a bounded relative score on the whole strip. One directly checkable approach is a continuous piecewise-affine score on a rational triangulation. For a fixed triple of triangles and integer carry, the row domain is a polytope and the relative height expression is affine. A proposed score can therefore be checked at its vertices, covering every real row. Curved old pieces need enclosing triangles for a sufficient test or separate exact checks. Include the two mixed rows of board 0363 explicitly: they force an old anchor above an outer point and can be absent from coarse grids. A uniformly bounded score would give a positive-area extension. A divergent exact lower bound for the single point would rule this strip out. The finite table settles neither outcome.
