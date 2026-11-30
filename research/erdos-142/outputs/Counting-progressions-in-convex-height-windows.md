# How many progressions survive a thickened height window?

**PROVED ON PAPER.** Write \(D=2k\), \(q=\theta^k\), where a fixed planar support of area \(0<\theta<1\) has \(C\) physical convex charts in the fundamental square. On each product chart take at most \(J\) disjoint differences of nested convex sets. Their union \(U\) has mass \(\mu>0\). Fix any torus slope \(b\). From a Haar-uniform offset \(x\), the host \(B_x\) consists of indices \(0\le n<N\) with \(x+nb\in U\). Define the average progression count per visit by
\[
 \Delta=\frac{\mathbb E_x T(B_x)}{N\mu},
\]
where each ordinary increasing three-term progression counts once. Then
\[
 \boxed{\mu\le C_{\theta,C}\,J(D+1)^3\theta^k
            \left(\frac{1+\Delta}{N}\right)^{2/(D+1)}.} \tag{1}
\]
The numerator is the mean of the progression count and the denominator is the mean number of visits. This result allows the host to contain progressions.

## Counting pairs that force a midpoint

For each hole \(K\subset O\), circumscribe a polytope with \(F\le 2D(3/r)^{D-1}\) facets and collar volume at most \(64DRr^2|K|\), for \(R=2D(D+1),\ r\le1/16,\ 32DRr^2\le1\). Divide the exterior of the polytope inside \(O\) by the *first* violated closed halfspace. This gives disjoint convex sets whose points lie in the chosen window. Zero-volume holes and chart boundaries may be discarded before Haar averaging because there are finitely many visits. Across all charts there are at most \(JC^kF\) patches and total collar volume at most \(64DRr^2Jq\). [Circumscribed polytope estimate](Nested-convex-shells-and-integer-visit-density.md)

For a fixed offset outside the null exception, color each visiting index in a patch by its patch, index parity, and the \(D\) parities of \(\lfloor x_i+n b_i\rfloor\) in fixed real lifts. There are at most \(Q=2^{D+1}JC^k F\) colors. If two different indices have the same color, their index midpoint is an integer. The average of the two physical orbit representatives lies in their convex patch, and the average of the two winding vectors is an integer vector. The physical midpoint therefore represents the orbit image of the index midpoint, which belongs to \(B_x\). Distinct unordered endpoint pairs give distinct increasing progressions. This remains true for periodic slopes and repeated orbit points.

Write \(H_x\) for the number of visits to the patches. Summing the number of pairs within each color and averaging gives
\[
 2\mathbb E T(B_x)+\mathbb E H_x\ \ge\ \mathbb E H_x^2/Q
                    \ \ge\ (\mathbb E H_x)^2/Q .
\]
The collar accounts for at most \(64DRr^2JqN\) expected visits. If it accounts for at least \(N\mu/2\), then \(\mu\le128DRr^2Jq\). Otherwise \(\mathbb E H_x\ge N\mu/2\), and using \(\mathbb E H_x\le N\mu\) gives \(\mu\le4Q(1+2\Delta)/N\). Combining these bounds gives
\[
 \mu\le J\left(128DRr^2q+
  \frac{2^{D+5}D\,3^{D-1}C^k(1+\Delta)}{Nr^{D-1}}\right).
\]
Balance the terms in powers of \(r\) by setting \(r=[2^{D+5}D\,3^{D-1}C^k(1+\Delta)/(Nq)]^{1/(D+1)}\). If \(r\) exceeds either allowed cutoff, \(\mu\le q\) implies the same final bound since \(1\le(256+32DR)r^2\). Raising the factor \(2^{D+5}D3^{D-1}C^k/q\) to the power \(2/(D+1)\) costs only a constant depending on \(C,\theta\). This proves (1).

Let \(\beta=\log_2(1/\theta)\). If \(0\le\sigma<1,\ \Delta\le N^{\sigma+o(1)}\), and \(\log J=o(\sqrt{\log N})\), then
\[
 \liminf_{N\to\infty}\frac{\log_2(1/\mu)}{\sqrt{\log_2 N}}
       \ \ge\ 2\sqrt{\beta(1-\sigma)}. \tag{2}
\]
For any sequence with bounded normalized deficit, \(\mu\le q\) implies \(k=O(\sqrt{\log N})\). Apply the arithmetic–geometric mean inequality to \(\beta(k+1/2)+(1-\sigma-o(1))\log_2N/(k+1/2)\). This proves (2) uniformly in dimension.

## Attaining the curve when the support controls endpoint separation

Suppose the same support has a bounded height \(0\le h\le B\) satisfying
\(h(p)+h(r)-2h(y)\ge\|p-r\|_2^2\) for every modular midpoint row on the support, using its ordinary representatives. Suppose the height is convex on each chart. A constant positive multiplier in front of the squared distance only changes constants below. Choose a width \(w=N^{-(1-\sigma)/k}/8\). Partition the height range of the sum on the product into bins of width \(w\). One bin occupies mass \(\mu\ge q\,w/(kB+w)\). This is a single allowed shell on each chart.

If all three indices of a row of spacing \(d\) visit this window, the squared Euclidean separation of its physical endpoints summed over coordinates is at most \(2w\). Thus every torus coordinate of \(2db\) is within \(\sqrt{2w}\) of zero. For independent Haar slope and offset, the image of the middle index is uniform and independent of the slope. For each nonzero \(d\), \(2db\) is Haar. Each row consequently survives with probability at most \(\mu(2\sqrt{2w})^{2k}=\mu(8w)^k\). There are at most \(N^2/4\) rows. At least one fixed slope gives \(\Delta\le N^\sigma/4\) after averaging only over the offset. On choosing \(k\) nearest to \(\sqrt{(1-\sigma)\log_2N/\beta}\), the displayed lower mass achieves (2) up to \(o(\sqrt{\log N})\) in its logarithm.

One can obtain a deterministic host of cardinality at least \(N\mu/2\) with at most \(N^\sigma |B_x|/2\) rows. At the good slope, maximize \(|B_x|-2T(B_x)/N^\sigma\); its mean is at least \(N\mu/2\). Exceptional offset improvements beyond the tradeoff (1) remain possible because its hypothesis concerns the average. The fixed finite inner polygon collection of the project's lower construction is an example with a certified chord inequality. One should specify the physical charts before invoking the theorem for a particular mask. [Lower-bound certificate](Ridge-fine-integer-lower-bound.md)

**COMPUTED.** A finite checker enumerates all phases for a periodic two-dimensional orbit and a punctured rectangular mask. It assigns the winding colors explicitly, verifies each forced midpoint and checks the averaged pair-count inequality with rational arithmetic. Its finite computation tests the combinatorial step rather than the asymptotic estimate. [Checker](../work/phase33_average_rows.py) · [Transcript](../work/phase33_average_rows.log)

