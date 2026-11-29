# Cyclic height blocks for integer intervals

Write $r_3(N)$ for the largest size of a subset of $\{0,\ldots,N-1\}$ without a nonconstant three-term arithmetic progression. This note gives an explicit integer example and a sufficient condition for improving a published lower bound. The condition is open.

## An interval construction

In $\mathbb Z/m$, choose a subset $S$ and an integer height $0\le h\le H$ on $S$. Whenever $x+z=2y$ in the cyclic group with $x,y,z\in S$, require $h(x)+h(z)\ge 2h(y)$, with strict inequality when $x\ne z$. A height level gives a progression-free set in the interval of length $m$. For coprime moduli the Chinese remainder theorem identifies the product with a cyclic group. The product set has size $|S_1||S_2|$ and the sum of heights satisfies the same inequalities with cap $H_1+H_2$. The two-block construction, its cardinality, and its integer interval bound are checked in Lean. Iteration gives the displayed inequality for any finite list of positive pairwise coprime moduli. [Lean source](CoprimeHeightBlocks.lean)

$$
r_3(Q)\ \ge\ \frac{\prod_i |S_i|}{1+\sum_i H_i},\qquad Q=\prod_i m_i .
$$

For any $N\le Q$, place an interval of length $N$ at a uniformly random point of the cyclic group. The expected number of members of any fixed level in that interval is $N/Q$ times the size of the level. Translating the intersection to $\{0,\ldots,N-1\}$ preserves ordinary progression-freeness, since distinct endpoints there remain distinct modulo $Q$. This gives the same lower bound on density at every smaller length.

Seven explicit blocks with $H_i\le4m_i$ gave the following counts. The last column counts all modular progressions inside each block with unordered distinct endpoints. Every such progression passed the integer height check.

| Modulus | Points | Maximum height | Progressions checked |
|---:|---:|---:|---:|
|35|12|5|18|
|143|43|97|236|
|323|94|618|1,138|
|667|193|917|4,829|
|1,147|334|3,668|14,793|
|1,763|512|3,877|35,110|
|3,127|903|12,401|109,049|

The product modulus is **6,818,299,114,022,030,635**. The height-354 level contains **1,183,792,935,736** integers. Its membership test reduces an integer modulo each of the seven moduli, checks the listed residues and sums their heights. The exact count is the coefficient of $t^{354}$ in $\prod_i\sum_{x\in S_i}t^{h_i(x)}$. This count uses integer convolution and a separate verifier that enumerates unordered endpoints. It demonstrates the construction on a specific interval. We have not established a record. [Certificates and search](../work/cyclic_height_blocks.py) · [Independent verifier](../work/verify_cyclic_product.py) · [Counts](../work/cyclic-product-check.json) · [Largest block](../work/cyclic-budget-3127.json)

## What would improve the leading constant?

Suppose that for each sufficiently large $M$ there are at least $(\log M)^2$ pairwise coprime moduli in $[M,2M]$ with $|S_i|/m_i\ge\theta$ for a fixed $0<\theta<1$, and $H_i\le M^{1+o(1)}$ uniformly. Choose $\log M\sim\sqrt{\log(1/\theta)\log N}$ and $k=\lceil \log N/\log M\rceil$ blocks. Then $Q\ge N$. The log-density loss is at most $k\log(1/\theta)+\log(1+\sum_iH_i)$, giving, with natural logarithms,

$$r_3(N)\ge N\exp\left[-\left(2\sqrt{\log(1/\theta)}+o(1)\right)\sqrt{\log N}\right].$$

Thus any fixed $\theta>7/24$ under these hypotheses improves the leading constant in the Elsholtz–Hunter–Proske–Sauermann construction. The seven individual densities do not establish this hypothesis. The finite example in $(\mathbb Z/7)^2$ has noncyclic ambient group. Its nineteen-point block yields $19^n/(52n+1)$ in $(\mathbb Z/7)^{2n}$ directly, and cannot serve as a cyclic factor of order 49. [Published lower bound, Theorem 1.1](https://arxiv.org/html/2406.12290v1#S1) · [Checked finite-field power construction](SevenTorusBlock.lean)

## Calibrating the target with the published construction

The published torus construction supplies, for each fixed $\epsilon>0$, a planar set of area at least $7/24-\epsilon$ and a bounded measurable height with midpoint gap at least the squared distance between the two endpoints in their usual representatives. Enlarge the height by an additive constant so its range is $[0,B_\epsilon]$. Choose distinct primes $p,q$ between $\sqrt M$ and $\sqrt{2M}$. Translate the $p$-by-$q$ subgroup uniformly on the torus. Its expected intersection density with the set equals the area. At least one translate attains that density. [Proposition 2.2 and construction](https://arxiv.org/html/2406.12290v1#S2)

The translated grid is parametrized by $\mathbb Z/(pq)$. Its map to the torus preserves midpoints. Distinct grid points have representative distance at least $1/\max(p,q)$. Multiply the height by $2\max(p,q)^2$ and round down. At distinct endpoints the real gap was at least two before rounding. Flooring the two endpoints loses strictly less than two in total, and flooring the middle can only help. The resulting integer height therefore has a strict gap and cap at most $4B_\epsilon M$. The prime number theorem supplies enough disjoint pairs for the hypothesis at $7/24-\epsilon$. This recovers the published leading constant as $\epsilon\downarrow0$ and identifies precisely the improvement the finite search seeks. This deduction uses the authors' torus theorem.

For a fixed finite union of polygons, translating the sampling grid only changes its point count by $O(p+q)$ relative to its area times $pq$ when the aspect ratios are bounded. Only grid cells meeting a polygon edge can contribute to this discrepancy. A positive limiting improvement must persist after dividing the gain by $pq$. A translated grid that beats $7/24$ at one finite modulus can therefore be explained entirely by its boundary.

## Height distributions and overlapping moduli

There are two extensions on paper. First, draw points uniformly and independently from the blocks, and let $V$ be the sum of the variances of their heights. For $V>0$, Chebyshev places at least three quarters of the product mass inside an interval of length $4\sqrt V$. Some integer level has probability at least $3/[4(1+4\sqrt V)]$. At $V=0$ one level carries all the mass. This gives the same scaling target if the standard deviations, in place of the height caps, are $M^{1+o(1)}$ or smaller. It explains why a few unusually large heights justify inspecting the histogram.

Second, arbitrary moduli $m_i$ may be used if their least common multiple is at least $N$. Choose independent uniform shifts $b_i$ modulo $m_i$ and retain each $x\in[0,N)$ for which $x+b_i\bmod m_i\in S_i$ for every $i$. The expected number retained is $N\prod_i |S_i|/m_i$. Some choice of shifts reaches this size. Two distinct interval endpoints have distinct images in at least one factor, so the sum-height inequality is strict on every retained nonconstant progression. Pigeonholing gives $r_3(N)/N\ge \prod_i(|S_i|/m_i)/(1+\sum_i H_i)$. Repeated factors carry no additional least-common-multiple growth. The variance version also follows by averaging over the shifts and a most probable height level of independent uniform block points.

The formal results cover the coprime product, rounding real heights and the full-modulus integer interval. The shift-averaging, scaling and variance deductions above have ordinary mathematical proofs here.

## A quadratic cost for long progressions

If a block of height cap $H$ contains an arithmetic progression of $2r+1$ distinct points, then $r(r+1)\le 2H$. Write the integer heights in order as $h(-r),\ldots,h(r)$. The central second difference is at least one, so in at least one direction the first step increases the height by at least one. Each subsequent step in that direction increases it by at least one more. The endpoint lies at least $1+2+\cdots+r$ above the center. On an ordinary progression the restriction is sharp, since $h(j)=j(j+1)/2$ takes integer values between zero and $r(r+1)/2$ on $[-r,r]$, with midpoint gap $d^2$ at every nonzero step $d$. Additional modular triples in a cyclic block may raise the necessary cap. [Height inequalities](HeightCurvature.lean)

## Exact minimum heights and the larger interval example

For each fixed odd cyclic set we can determine its least admissible integer cap without solving a linear program. Reverse the desired height, writing $g=H-h$, and start every $g(y)$ at zero. For every distinct endpoint pair with middle $y$, raise $g(y)$ to at least $\lfloor(g(x)+g(z)+2)/2\rfloor$. Every feasible nonnegative reversed height dominates every iterate, by induction. If an iterate crosses a proposed cap, that cap is impossible. Below the cap the finite integer iteration must stabilize. At the fixed point the inequalities hold, so reversing about its maximum gives a height that attains the smallest cap. For odd moduli the coincident-endpoint constraints are automatic.

On the seven sets in the table, the true minimum caps are **4, 61, 330, 515, 2,012, 2,108 and 6,561**, in that order. A separate integer linear program also returned the first three optima. The calculation concerns the listed sets, and optimizing over other sets of the same size is a different question. [Exact iteration](../work/minimum_cyclic_height.py) · [Independent optimization](../work/minimum_height_milp.py) · [Independent results](../work/cyclic-minimum-independent.jsonl)

A search across combinations of our certificates found a larger set on the **same interval of length 6,818,299,114,022,030,635**. The height-242 level has **3,025,537,300,568** members, up from 1,183,792,935,736. Truncated integer convolution found it, then the independent verifier recomputed the entire histogram using Python integers and rechecked every nontrivial progression in each block. The benefit comes largely from changing the height labels on the same underlying sets. [The seven exact filenames](../work/cyclic-low-product.json) · [Full histogram maximum and progression counts](../work/cyclic-selected-product.json) · [Combination search](../work/cyclic_low_layers.py)

A second experiment translated the sampled polygon grid before selecting the starting set. With a height budget of $32m$ the retained counts at $m=1,147$, $1,763$ and $3,127$ were $348$, $532$ and $929$, respectively. All three densities exceed $7/24$. The corresponding starting polygons already supplied $346$, $532$ and $928$ points. Only two, zero and one extra points survived beyond those finite polygon counts. These examples give no evidence of a fixed positive density gain beyond boundary sampling. [1,147-point ambient group](../work/cyclic-room-1147.json) · [1,763-point ambient group](../work/cyclic-room-1763.json) · [3,127-point ambient group](../work/cyclic-room-3127.json)

## An alternative to chasing denser planar sets

More generally suppose the height caps are $M^{\gamma+o(1)}$ for some constant $\gamma>0$. The two terms in the log-density loss are $\log(1/\theta)\log N/\log M$ and $\gamma\log M$. Balancing them gives leading constant $2\sqrt{\gamma\log(1/\theta)}$. The actual target in this framework is therefore $\gamma\log(1/\theta)<\log(24/7)$. For example, density $1/4$ with a proved cap exponent below $0.88880378$ would suffice. This gives the exact height optimizer a second research use. It can search for slower growth in the minimum heights even if the block density is smaller.

A three-dimensional torus set satisfying the published squared-distance midpoint inequality would give $\gamma=2/3$ when sampled at three distinct, comparable primes. The rounding proof above applies verbatim, with the largest prime squared setting the cap. Its target volume is $(7/24)^{3/2}\approx0.157518$. A product of the planar construction with a half-circle reaches only $7/48\approx0.145833$. A gain from this route needs a genuinely three-dimensional construction, and none is exhibited here.
