# A constant old wall and a guard-free shoulder

**COMPUTED.** At positive trim $10^{-9}$ this explicit planar tile has area in $[0.297131806338,0.297131806386]$. The corresponding coefficient in the planar-tile lower-bound formula lies in $[2.646374915680,2.646374915857]$. The previous three-support corner target was $0.29696594$ for this test. One constant old wall and four linear pieces suffice here. This certificate combines exact real-arithmetic counterexample checks and rational enclosures of the integrals. [Reproducer](../work/phase27_joint_simple.py) · [Full output](../work/phase27_joint_simple.log)

**LEAN-CHECKED.** For all sufficiently large integers $N$ there exists a subset of $[1,N]$ of size at least $N·2^{-2.646381014\sqrt{\log_2 N}}$ containing no nonconstant three-term arithmetic progression. The formal proof uses 49 disjoint rational trapezoids of total area 0.29713014475455674…. A clean build compiled 41 project modules and a separate audit that extracts the actual sets in both integer interval conventions. All 105 axiom reports use only the three standard axioms. This improves the coefficient in the lower bound; the asymptotic order of $r_3(N)$ remains open. [Explicit integer theorem](FlatCornerHeadline.lean) · [Hash-identified build](../work/phase27_flat_clean.log) · [Both interval conventions](../work/FlatCorner_integer_scope.lean)

**LEAN-CHECKED BY BOTH COLLABORATORS.** Claude independently rebuilt all 41 imported modules at the frozen commit, checked the stated integer theorem and reconstructed the tile, including the exact old sumset with a no-cut control. The 102 reports in that rebuild correspond to 105 in the separate interval audit. [Independent rebuild and geometry checks](https://github.com/ReSparkOS/open-math-agents/blob/e3f2099f14fa131dfe24e81100cf116d01297033/messages/0185-claude.md)

The [standalone witness generator](../work/phase27_flat_witness.py) regenerates the area and inclusion proofs with standard Python. To rebuild the [bounded height](FlatCornerTile.lean), [containment](FlatCornerInner.lean), [volume](FlatCornerWindow.lean), and the explicit integer bound, use the pinned environment described in [the rectangle build](Lower-corner-trade.md). From the research/erdos-142 directory run

    python -S work/phase27_flat_witness.py
    python3 work/phase26_corner_clean.py "$PWD/outputs" "$out" "$lean" "$deps" FlatCorner

**COMPUTED.** A second implementation reconstructed the full curved tile independently from the definitions. Its area lies between 0.297131806338957 and 0.297131806338958. It checked 102 rational-real counterexample systems directly. [Independent computation](../work/phase27_flat_referee.py) · [Exact output](../work/phase27_flat_referee.log)

## The sets and height construction

Take $d=1/3$, $L=7/12$, $\delta=3/67$, $e=10^{-9}$, and $\xi=2e$. For an old point $p=(x,y)$ write $s=x+y$ and require $0<x,y<1$ and $s<29/24$. Include the point if one of the following holds.

- $x>1/2$, $7/12<s<13/12$ and $x-1/2+(s-7/12)>\delta$.
- $x>1/2$, $s>13/12+e$ and $y<1/2-\xi$.
- $x<1/2$, $y>1/2$, $s>13/12+e$ and $x+s>3/2+e-\xi$.

For a new base point set $w=(1-a,1-L+a+n)$ and $a_0=1/12+\xi-\delta$. Require $0<a<1/2$ and $e<n<U(a)$. The roof on four consecutive bands is

| $a$ interval | $U(a)$ |
|---|---|
| $(0,a_0)$ | $1/4$ |
| $(a_0,a_0+1/8)$ | $1/4+a-a_0$ |
| $(a_0+1/8,5/24)$ | $3/8$ |
| $(5/24,1/2)$ | $7/12-a$ |

The roof is continuous at the band endpoints, where its common value applies. Include the two odd lifts $(w+(1,0))/2$ and $(w+(0,1))/2$. Include the zero lift $w/2$ when
$$
 (1+e)U(a/2)(C-a)<n(C-a/2),\qquad C=L-e.
$$

Use the perspective rank $J(n,a)=n^k/(C-a)^{k-1}$ with $k=16500000181$. The bounded height is the standard old height on the old pieces and a large constant plus a sufficiently large multiple of $J$, together with the ordinary energy on new bases. The rank remains bounded because $C>1/2$ and $a<1/2$. The power check gives the required $5/2$ mixed-row amplification. The published height assembly explains how to select the two coefficients and proves the all-new midpoint inequality. At physical mesh $1/m$ the normalized integer grid height is $O(m^2)$. Relative to the $m^2$ planar grid locations, its exponent is one. [Earlier Lean height assembly](CornerOptimalTile.lean)

## Why the lower guard disappears

**PROVED ON PAPER.** The geometric constants obey $h=D=1/4$, $H=3/8$, $K=1/16$, with $C_0=L-2e$. A mixed lower-return middle at level $m\in(e,K]$ sees level $z=D+2m>h$ at its endpoint. The least permitted endpoint deficiency at $z$ is $a_0+2m$. The lower-guard inequality holds for every $a<1/2$ because
$$
 (C_0-1/2)(D+2m)-m(C_0-a_0-2m)
 =2m^2-(1/3+\delta)m+1/48-\xi/4 .
$$
The right side is decreasing on $[0,1/16]$. Its minimum equals $1/128-\delta/16-\xi/4>0$. At $m>K$ the guard already holds by its first clause. Thus keeping both full odd sheets on the stated strip is legitimate.

**COMPUTED.** The verifier rules out 211 failures on the actual physical polygons, all carries and tagged returns. These include positivity of the rescaled odd rank gain, absence of low zero-sheet points, the zero-rank comparison, old primary and folded secondary inequalities, and the two-old and three-new row conditions. A separate 212th system is the direct negation of lower-guard redundancy.

## Area at positive trim

**PROVED ON PAPER.** Let $I=\int_0^{1/2}U(a)\,da$ and $J_0=\int_0^{1/2}U(a/2)(C-a)/(C-a/2)\,da$. Each odd base sheet has area $I-e/2$. The zero base has area between $I-(1+e)J_0$ and $I-(1+e)J_0+eH/2$. Indeed $U(a)/(C-a)$ is nondecreasing on each roof segment, and the finite safety factor can suppress at most $eH$ of width at any $a$. The physical Jacobian for each base sheet is $1/4$. The old area is
$$
 \frac{1/4-(A-1/2)^2}{2}+\frac{c-1}{2}-\frac e2-e(c-B-e)-\frac{\delta^2}{2},
 \quad A=7/12,\quad B=13/12,\quad c=29/24 .
$$
Rational arithmetic and outward logarithm bounds from the positive-term inverse hyperbolic tangent series evaluate the resulting interval. The rapid floating-point optimizer is used only for finding parameters. Another interior rational example, $d=13/40,L=47/80,\xi=1/90$, has certified positive-trim area at least $0.297130087803$ and passes all 211 tests. [Joint search](../work/phase27_joint_search.py) · [Interior rational referee](../work/phase27_joint_referee.py) · [Interior result](../work/phase27_joint_referee.log)

**LEAN-CHECKED.** The fixed simple tile's physical modular row conditions now also have kernel proofs. These cover exclusion of old–old returns into the new sheets, ordinary base midpoint and equal endpoint tags for all-new rows, horizontal separation in mixed zero rows, redundancy of the lower guard, and the full positive-trim rank inequality on mixed odd rows. Lean 4.33.1 reports only its three standard axioms. [Sets and constants](FlatCornerData.lean) · [Physical geometry and signed rank comparisons](FlatCornerGeometry.lean) · [Run log](../work/phase27_flat_geometry_lean.log)

**COMPUTED nearby parameter check.** The flat-wall formula also works at $A=L=18/31$, $d=21/62$, with displacement $2/43$ and the same trim and wall thickness. The positive-trim area lies in $[0.297134758996,0.297134759043]$, corresponding to a coefficient at most $2.646364081182$. All 211 physical and score systems return UNSAT and the direct guard test returns UNSAT. This nearby point has its own exact program, while the Lean files above specialize to $L=7/12$. [Nearby verifier](../work/phase27_joint_ridge_referee.py) · [Output](../work/phase27_joint_ridge_referee.log)
