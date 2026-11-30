# A genuine first density increment whose retained rows admit no second common gain at the same bounds

**PROVED ON PAPER.** The [equal-fibre construction](Sparse-first-increments-with-equal-integer-fibres.md) gives arbitrarily large integer sets without a three-term progression, with equal initial row sizes and a synchronized density increment at exactly the length scale of [the integer increment lemma](Simultaneous-increments-in-integer-fibres.md). In the retained grid every row has the same new density $\beta$. For all sufficiently large examples, the whole-row alternative and the common-progression alternative of that lemma both fail if reapplied using only the relative density and the number of retained rows. This failure holds for every second fine target of the required length, including targets chosen after inspecting the entire grid. The theorem concerns iteration on this retained grid. A strategy that chooses a different first increment or uses additional information about the ambient integer set remains possible.

## Exact discrepancy on every target

**PROVED ON PAPER.** The first common fine progression has length $p$, an odd prime. On each of its retained rows the occupied sites form an invertible affine image of the same progression-free set $B\subseteq\mathbb F_p$, of size $K$ and density $\beta=K/p$. The construction repeats all $p(p-1)$ affine maps equally often. Let $U$ be any set of $s>0$ fine sites, and let $D_i$ be the occupied fraction of $U$ on row $i$. Uniform averaging over the retained rows gives
$$
\mathbb E D_i=\beta,\qquad
\mathbb E(D_i-\beta)^2=\frac{\beta(1-\beta)(p-s)}{s(p-1)}.
$$
For a single site the affine image is uniform. For two distinct sites their images are a uniform ordered pair of distinct elements. Thus the off-diagonal covariance of the occupancy indicators is $-\beta(1-\beta)/(p-1)$, giving the formula on summation. Row replication preserves both averages. The same identity holds when each coarse residue modulo $p$ applies its own arbitrary affine change of fine coordinates, since each occupied bucket in the construction contains full copies of the orbit.

**LEAN-CHECKED.** For every finite field, every centered real profile $f$ and every target $U$, the sum of squared discrepancies over invertible affine maps is exactly $s(p-s)\sum_x f(x)^2$. The formal proof first sums over all slopes, then removes the zero slope. Taking $f=1_B-\beta$ gives the displayed variance after dividing by the orbit size and $s^2$. The formal file covers the variance identity. The embedding and the asymptotic argument are proved on paper. [Lean theorem](AffineOrbitVariance.lean)

**PROVED ON PAPER.** For any $\sigma>0$, at most $\beta/(s\sigma^2)$ of the rows can have $D_i\ge\beta+\sigma$. More generally, choosing any fraction $0<f\le1$ of the rows after seeing the target changes its density by at most
$$
\sqrt{\frac{1-f}{f}\,\frac{\beta(1-\beta)(p-s)}{s(p-1)}} .
$$
The second inequality follows by taking the inner product of the centered density with the centered indicator of the selected rows and applying Cauchy–Schwarz. This estimate applies simultaneously to all targets and coarse filters.

## Applying the length and density thresholds

**PROVED ON PAPER.** Take $\sigma=\beta^2/10000$ and $t_2=\lfloor\beta^2\sqrt p/4000\rfloor$. For every target of size at least $t_2$, the proportion of improved rows is at most $10^8/(\beta^3t_2)$. The synchronized conclusion requires at least $\beta^4/48000000$. The upper estimate is strictly smaller as soon as $\beta^7t_2>48000000\cdot10^8$. The packet construction has $\beta^9\sqrt p\to\infty$, hence satisfies this inequality eventually. No single full row gains at all. In particular this obstruction persists with arbitrarily long first and second target lengths and arbitrarily many rows. A numerical constant in this comparison can be replaced by any other fixed positive constant without changing the conclusion for sufficiently large $p$.

**COMPUTED.** The [finite verifier](../work/phase14_affine_packet_variance.py) checks the exact variance identity for every nonempty target at three primes. It also verifies that independent coordinate changes in different buckets preserve the orbit, and checks an adaptive coarse filter selected from the actual counts. The [embedding verifier](../work/phase14_sparse_first_output.py) checks integer progression-freeness in a separate explicit example and exact large-parameter thresholds.

    python work/phase14_affine_packet_variance.py
    python work/phase14_sparse_first_output.py

