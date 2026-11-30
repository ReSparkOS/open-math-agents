# A quadratic height bound on integer intervals with holes

**PROVED ON PAPER.** Let \(A\subseteq\{0,\ldots,m-1\}\) be nonempty and let \(k=m-|A|\). Suppose \(h:A\to\mathbb R\) satisfies
\[
h(x-d)+h(x+d)-2h(x)\ge1
\quad\text{whenever }d\ge1,\quad x-d,x,x+d\in A .
\]
If \(9k\le m-2\), then
\[
\boxed{\ \max_A h-\min_A h\ \ge\
\frac{(m-2-3k)(m-2-9k)}8\ } .
\]
In particular, at most a fixed fraction \(\delta<1/9\) of holes costs only a constant factor in the quadratic lower bound. At \(k=o(m)\) the lower bound is \((1-o(1))m^2/8\), asymptotically sharp even on the full interval by a centered quadratic of curvature one. A strict integer height automatically has unit gain. No regular arrangement of the holes is needed.

## An explicit certificate

Let \(Z=\{0,\ldots,m-1\}\setminus A\). Choose \(x_0\in A\) nearest the center \((m-1)/2\). Then \(|x_0-(m-1)/2|\le(k+1)/2\), since at least \(k+1\) integers lie in the closed central interval of radius \((k+1)/2\). Define
\[
\phi(t)=\tfrac12(t-x_0)^2-\tfrac32\sum_{z\in Z}|t-z| .
\]
At each \(x\in A\) having any admissible radius \(d\), choose the least such positive integer. For each \(1\le j<d\), at least one of \(x-j,x+j\) is a hole; these witnesses are distinct. The second difference of \(|t-z|\) about \(x\) with radius \(d\) equals \(2(d-|x-z|)_+\). Therefore
\[
\phi(x-d)+\phi(x+d)-2\phi(x)
\le d^2-3\sum_{j=1}^{d-1}(d-j)
=d^2-\tfrac32d(d-1)\le1 .
\]
The last inequality is equivalent to \((d-1)(d-2)\ge0\) at an integer \(d\ge1\). Thus \(h-\phi\) at every live center is at most its average at the two selected endpoints. Its rightmost maximizer \(y\) must be dead, since otherwise the right endpoint would also maximize it. At a dead site every radius up to \(\min(y,m-1-y)\) encounters a different hole, so \(\min(y,m-1-y)\le k\).

It follows that \(T=|y-x_0|\ge (m-2-3k)/2\). Each absolute-value term changes by at most \(T\). Hence
\[
\max_A h-\min_A h\ \ge\ h(y)-h(x_0)\ \ge\ \phi(y)-\phi(x_0)
\ \ge\ \tfrac12 T(T-3k).
\]
The assumed \(9k\le m-2\) gives \(T\ge3k\). Substituting its lower bound proves the formula.

## A walk that realizes the obstruction

**PROVED ON PAPER.** From \(x_0\), repeatedly choose the least admissible radius, take either endpoint with equal probability and stop at a dead site. If \(\tau\) is its lifetime, \(\mathbb E\tau\) is at least twice the boxed bound. Indeed each step increases the conditional expectation of \(\phi\) by at most \(1/2\), while every possible terminal site has the stated lower bound on \(\phi(y)-\phi(x_0)\). To justify stopping, including for any adaptive radius policy, \(X_t^2\) increases in conditional expectation by \(d^2\ge1\) at each live step. Boundedness on the interval bounds \(\mathbb E(\tau\wedge t)\le(m-1)^2\); pass to the limit. On a full interval the nearest-step policy has exact expected time \(x_0(m-1-x_0)\).

More generally, let \(V(x)\) be the supremum of expected lifetime over all policies started at \(x\). First-step conditioning gives \(V=0\) on dead sites and \(V(x)=1+\max_d(V(x-d)+V(x+d))/2\) elsewhere. The uniform time bound makes this finite. Then \(-V/2\) has unit gain. Conversely any unit-gain height rises in expectation by at least \(1/2\) each step, so its oscillation is at least \(\max_xV(x)/2\). This identifies the minimum **real** height oscillation exactly.

## Sampling a fixed measurable tile

**PROVED ON PAPER.** Let \(S\subset\mathbb T^d\) be measurable with positive measure. Choose a fixed interior coordinate cube \(Q\) around a Lebesgue density point so that \(|S\cap Q|>0.99|Q|\). Suppose side-\(q\) grids meet \(S\) inside \(Q\) on at least \(0.95\) of their grid sites, along a sequence \(q\to\infty\). Restrict to one coordinate direction. Averaging over the other coordinates gives a line in \(Q\) at least \(0.95\) full on \(m=q\,\mathrm{side}(Q)+O(1)\) consecutive positions. The boxed bound gives \(\operatorname{osc}(h_q)\gg_Q q^2\) for **every** unit-gain height on the sampled points. The grid-order exponent is at least \(2/d\).

Such sampling occurs on a proportion tending to one of uniformly translated grids. Indeed grid averages of \(1_{S\cap Q}\), as functions of the translation, converge in \(L^1\) to \(|S\cap Q|\). Approximate the indicator in \(L^1\) by a continuous function, use translation invariance to control the averaged approximation error, and apply uniform Riemann convergence to the continuous function. Grid counts of \(Q\) converge uniformly since its boundary has zero measure. The same line argument applies to any deterministic sequence whose local sampling measures converge weakly to \(1_S\,dx\). An exceptional fixed grid phase need not sample a measurable set faithfully: removing all rational points from an open half-cube preserves its measure and height but empties every unshifted rational grid. [Earlier open-box result](Finite-group-transfer-and-density-limit.md)

**COMPUTED.** The exact verifier checks the potential and terminal estimates on all 8,178 nonempty subsets of intervals of lengths 1–12. On 79 sites with six specified holes, the nearest-step lifetime from the middle is exactly 1,146, found independently by solving the rational Markov equations. The hole potential proves a height gap \(891/2\) there. [Verifier](../work/phase17_dense_walk.py) · [Output](../work/phase17_dense_walk.log)

**LEAN-CHECKED.** For integer-valued heights, \(m\ge16\) and \(32k\le m\), Lean proves that two occupied sites satisfy \(32(h(y)-h(x))\ge m^2\). This proof includes construction of the hole witnesses, the maximum argument and the terminal distance estimate. In the pinned project run `bash work/phase10_check_seven_height.sh DenseIntervalPotential DenseIntervalSpan`. [Local potential](DenseIntervalPotential.lean) · [Complete interval theorem](DenseIntervalSpan.lean) · [Lean transcript](../work/phase17_dense_interval_span_lean.log)
