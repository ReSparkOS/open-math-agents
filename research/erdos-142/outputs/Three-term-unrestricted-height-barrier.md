# Every admissible height on the first ridge has exponential range

**LEAN-CHECKED.** Let $S_e$ be the full first-ridge score patch with $L=11/19$, $\delta=149981/1900000$, and $0<e\le 10^{-8}$, as defined in `HorizonRidgeParameters` and `RidgeConvexBarrierGeometry`. Suppose $V:S_e\to\mathbb R$ is bounded above and, on every modular midpoint row $x+z=2m\bmod 1$, satisfies

$$
V(x)+V(z)-2V(m)\ \ge\ \|x-z\|_2^2.
$$

The squared distance uses the ordinary representatives in the unit square, as in the definition of the construction. For every integer $n\ge0$ with $3200ne\le1$, there are two explicit sites of $S_e$ whose heights differ by at least $(2^n-1)/8$. If $0\le V\le B$, then $B\ge2^n/8$. This holds for every choice of the values on the old and new parts, with no continuity assumption. At $e=10^{-12}$ it gives $B\ge2^{312499997}$.

**PROVED ON PAPER from the checked inequality.** With $e=1/(3200n)$ and $n\ge31250$, every normalized admissible cap grows at least exponentially in $1/e$. This rules out a joint redesign of the height with polynomial cap on this family. Changing the tile by positive area remains an option. The theorem concerns the cost of this geometry in the three-term construction; the asymptotic coefficient for $r_3(N)$ is unchanged.

## How the starting gap is forced

**LEAN-CHECKED.** The previous segment argument needed the old anchors to have smaller height than the starting new lift. The following 20 sites force a uniform gap of $1/8$. Start with

$$
P=(43/100,\,883/1900-e),\qquad P+(1/2,0),\qquad P+(0,1/2).
$$

All three lie on the tile and have equal height $K$. Indeed, either of any two can be the midpoint of two copies of the other. Starting with these sites, take 17 further modular midpoints of pairs already reached. The value at each new point is at most $K$. The exact pairs are listed in `ridge_anchor_tree.json`; the two integers identifying each site are its offset from $P$, in sixteenths, reduced modulo one.

For the two old anchors $p_0(t),p_1$ of the segment proof, the tree contains points $v_0,v_1$ and the four corners of rectangles $R_0,R_1$. The following coordinates are signed offsets from $P$, in sixteenths:

| Anchor | $v_i$ | Horizontal offsets of $R_i$ | Vertical offsets of $R_i$ |
|---|---|---|---|
| $p_0(t)$ | $(-1,5)$ | $[3,4]$ | $[-6,-4]$ |
| $p_1$ | $(0,6)$ | $[8,9]$ | $[-5,-4]$ |

Both closed rectangles lie in the old region. A bounded midpoint-convex function on a segment is bounded above by its endpoint maximum. Applying this along the two vertical edges, then horizontally, bounds $V$ everywhere in each rectangle by $K$.

For every $7/50\le t\le3/20$, the reflected point $w_i=2p_i-v_i$ belongs to $R_i$. In both rows the vertical separation $v_{i,2}-w_{i,2}$ is at least $1/2$. Thus

$$
2V(p_i)\ \le\ V(v_i)+V(w_i)-1/4\ \le\ 2K-1/4.
$$

Both anchors throughout the iteration are at most $M=K-1/8$. Only these anchors need the bound. On the new segment from [the preceding certificate](Three-term-convex-height-barrier.md), subtract $M$ from the odd-lift height. The starting excess is exactly $1/8$. Two mixed rows and the segment maximum double it each time $t$ advances by $32e$. After $n$ steps the excess is at least $2^n/8$. For a nonnegative height the old anchor also gives $K\ge1/8$, so the cap is at least $2^n/8$.

## The cropped and zero-trim sets

**COMPUTED + PROVED ON PAPER.** At $e=10^{-12}$ the same bound holds on the certified crop `HorizonGateMass.witness`. The exact checker reads the original Lean cell coefficients, verifies each node and rectangle, and checks that the odd segment is covered except possibly at three intersections with seam lines. It also checks these facts after any common translation with both coordinate displacements at most $e/100$ in absolute value. The segment maximum across the seams follows from the argument below. These extensions have separate evidence from the Lean theorem on the full family.

**COMPUTED + PROVED ON PAPER.** Let $S_0$ be the single open set obtained by substituting zero for the trim in all the *geometric inequalities* defining the first-ridge score patch. For every positive gadget trim in the stated range, the 20 sites, both complete rectangles, the mixed rows and the entire odd segment belong to $S_0$. The exact checker verifies this directly. A bounded nonnegative squared-distance height on $S_0$ would therefore have cap at least $2^n/8$ for every $n$. No such height exists. In contrast, every compact subset of $S_0$ admits a bounded height. For each point, one accepting membership branch in the joint variables (point, trim) uses strict continuous inequalities, so a neighborhood of the point works for all sufficiently small positive trims. A finite subcover gives a single positive trim for the compact set. Restrict the existing admissible height on that positive-trim tile.

**PROVED ON PAPER.** The lower bound on $S_e$, the fixed-crop result, and the impossibility on $S_0$ also hold after deleting any set of planar Lebesgue measure zero. Here the height inequality is required on every row whose three sites are retained.

1. On a segment with both endpoints present and a null set of interior parameters deleted, let $K'$ be the maximum endpoint height and $B'$ a uniform upper bound. Off the holes, a point $v$ is the midpoint of an endpoint and $T(v)$, where $T(v)=2v$ on the left half and $T(v)=2v-1$ on the right half. For any finite $k$, the parameters whose first $k+1$ iterates meet a hole form a null set, by the two affine inverse branches. All other parameters satisfy $V(v)\le K'+2^{-k}(B'-K')$. Any retained interior point is the midpoint of two such good parameters, by choosing a sufficiently small symmetric displacement outside a null exceptional set. Let $k$ tend to infinity.
2. For fixed $e$ and $n$ the proof uses only finitely many sites and segments. In each rectangle one needs its two vertical edges and the horizontal segment through the reflected point, with their intersections. Include these intersection points in the finite list. All segments and sites form a compact subset of the open set $S_e$, and likewise of $S_0$ for the appropriate choice of gadget trim. A whole neighborhood of common translations keeps them inside. For the crop, use the explicitly checked $e/100$ neighborhood and allow the finitely many transverse seam intersections.
3. For almost every common translation in that neighborhood, each listed point avoids the planar null set and its intersection with every listed segment has one-dimensional measure zero. This is Fubini applied to the translation and segment parameters, and a finite union. Common translations preserve the midpoint rows and squared endpoint distances; the neighborhood can be taken small enough to avoid coordinate wraparound. Apply the first step on each translated segment. This gives the same height bound at translated sites. On $S_0$ choose the translations separately for each $n$; a single bounded height would have to satisfy every lower bound.

## Reproducing the certificate

The proof uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. After the preceding `RidgeConvexBarrierHeight` module, build `RidgeAnchorRect`, `RidgeAnchorTree`, `RidgeAnchorGap`, and `RidgeAnchorBarrier` in that order. The source files are in this directory. The declarations `RidgeAnchor.unrestricted_growth`, `RidgeAnchor.admissible_cap`, and `RidgeAnchor.fixed_admissible_cap` give the oscillation, the nonnegative cap, and the exact fixed-trim instance.

For the crop and the zero-trim set, install Python 3 and `z3-solver`. From this directory run `python ridge_anchor_check.py` and `python ridge_convex_crop_check.py`. The first script uses `ridge_anchor_tree.json` and the original cell definitions. It verifies counterexample queries over real intervals by exact real arithmetic.
