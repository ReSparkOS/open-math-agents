# A progression-free subset at the scale of the average progression count

**PROVED ON PAPER.** Let \(B\) be a nonempty finite set of integers. Count an increasing three-term arithmetic progression once, and let \(T(B)\) be their number. Write \(r_3(K)\) for the maximum size of a progression-free subset of \(\{0,\ldots,K-1\}\). For any integer \(K\ge\max(1,T(B)/|B|)\), the host \(B\) has a progression-free subset of size at least
\[
 \frac7{32}|B|\frac{r_3(K)}K. \tag{1}
\]
In particular, for \(t\ge1\) the worst possible relative independence number of a finite integer host satisfying \(T(B)\le t|B|\) lies between \((7/32)r_3(\lceil t\rceil)/\lceil t\rceil\) and \(r_3(\lceil t\rceil)/\lceil t\rceil\). The interval of length \(\lceil t\rceil\) gives the upper bound. This comparison uses the actual integer extremal function at the smaller scale. The few-progressions host problem and the random affine selection method have prior literature, including O'Bryant’s quantitative Behrend-type bound and his account of the earlier cardinality comparison of Komlós, Sulyok and Szemerédi. We make no priority claim. [O'Bryant, *Thick subsets that do not contain arithmetic progressions*](https://arxiv.org/abs/0912.1494)

## A weighted inequality with prescribed spacings

Assign weights \(w_x\ge0\) of total \(W\). Choose a set \(D\) of \(s<4K\) distinct positive spacings and let \(T_w\) be the sum, over rows of spacings **outside** \(D\), of their smallest site weight. There exists a progression-free subset of weight at least
\[
 \gamma\left(W-\frac{T_w}{2(4K-s)}\right),\qquad
 \gamma=\frac{r_3(K)}{4K}. \tag{2}
\]
This guarantees the same site marginal \(\gamma\) before alterations for all weight profiles. Rows in \(D\) then cost no alteration.

Take an optimal cap \(C\subset[0,K)\cap\mathbb Z\). On the unit circle use the half-open arcs \([j/(2K),j/(2K)+h)\) with \(j\in C\), \(h=1/(4K)\). Their union \(U\) lies in the first half-circle. If \(y-z,y,y+z\) lie in \(U\), their representatives satisfy the ordinary midpoint relation since their midpoint discrepancy is an integer strictly between \(-1\) and \(1\). Replacing the three representatives by their left endpoints gives a discrepancy of absolute value strictly less than \(2h\), itself a multiple of \(2h\). It vanishes, so all three arc labels are equal. Within one arc, if \(y\) is distance \(t\) from its left endpoint, the possible circle steps have total length \(2\min(t,h-t)\) up to boundary points. In particular \(\|z\|<h/2\) except possibly on a null set. Integrating gives the probability \(|C|h^2/2=\gamma/(8K)\) for independent uniform middle and step.

Use independent uniform slope \(a\) and offset \(b\), and keep \(x\in B\) if \(ax+b\in U\). The middle image and step \(ad\) are independent Haar variables for any fixed nonzero integer spacing \(d\). Restrict slopes to \(G=\{a:\|ad\|\ge h/2,\ d\in D\}\), of measure at least \(1-sh\). All sites still have selection probability \(\gamma\) thanks to the offset. All designated rows disappear, and each other row has conditional survival probability at most \(\gamma/[2(4K-s)]\). For each surviving row mark a minimum-weight vertex and remove the union of the marked vertices. The expected removed weight is bounded above by the sum of the charges, proving (2). Setting \(D=\varnothing\), \(w=1\) and \(K\ge T(B)/|B|\) gives (1).

For the purpose of maximizing the guaranteed **cardinality** this linear charge has an exact simplification. Normalize a nonzero profile by its maximum and put \(H_z=\{x:w_x\ge z\}\). For \(0<z\le1\), integrating \(|H_z|\) gives \(W\), and integrating its residual row count gives \(T_w\). Thus some unweighted threshold host attains at least the weighted numerical guarantee in (2). Weights still give information when the objective really is weighted.

## A sufficient test for improving the true integer lower bound

**PROVED ON PAPER.** Put \(L=\log_2 N\) and \(F(N)=\log_2(N/r_3(N))\). Suppose that for every sufficiently large \(N\) a host \(B_N\subset[0,N)\cap\mathbb Z\) satisfies
\[
 |B_N|\ge N2^{-(u+o(1))L^a},\qquad T(B_N)/|B_N|\le N^{\sigma+o(1)}
\]
for fixed \(a>0,\ u\ge0,\ 0<\sigma<1\). Then
\[
 \limsup_{N\to\infty}\frac{F(N)}{(\log_2 N)^a}\le\frac{u}{1-\sigma^a}. \tag{3}
\]
To prove it, fix \(\sigma<\sigma'<\tau<1\), choose \(K=\lceil N^{\sigma'}\rceil\) so that \(K<N,\ \log_2 K\le\tau L\) eventually, and apply (1). This gives \(F(N)\le (u+o(1))L^a+F(K)+\log_2(32/7)\). For \(v>u/(1-\tau^a)\) absorb the error and the constant into \((v(1-\tau^a)-u)L^a\) for every sufficiently large \(N\). Strong induction gives \(F(N)\le v L^a+C_v\), taking \(C_v\) large enough for the finitely many base values. Let \(v\) and then \(\tau\) decrease to their thresholds. This argument works without any initial bound on the normalized limit superior.

**IDEA.** At \(a=1/2\) a host with \(u=1,\ \sigma=1/4\) at every large size would yield coefficient **2** by (3). A single application of the existing integer coefficient 2.646363597 would instead give 2.3231817985. These numbers are conditional. A candidate host needs to establish both its size and its progression count across scales. For an improvement at general fixed \(\sigma\), the target is \(u<2.646363597(1-\sqrt{\sigma})\). [Current integer lower bound](Ridge-fine-integer-lower-bound.md)

**PROVED ON PAPER.** When the host lies in an interval and is available at all sufficiently large scales, restricting a larger host to a short affine interval yields the stronger threshold \(u<2.646363597\sqrt{1-\sigma}\). In the illustrative case above this gives coefficient \(2/\sqrt3\) under the same hypothetical host assumption. The within-host guarantee (1) also works for integer hosts of unbounded diameter. [Matching restriction and block construction](Sharp-integer-host-density-at-a-given-progression-budget.md)

**PROVED ON PAPER.** For the first \(n\) positive squares, O'Bryant's count \(T=O(n\log n)\) and (1) give an unconditional subset of size at least \(n\,2^{-(2.646363597+o(1))\sqrt{\log_2\log_2 n}}\) without an increasing three-term progression. The square application was already given by O'Bryant with his explicit earlier coefficient. This deduction imports the current integer lower bound into that setting. [O'Bryant, proof of Corollary 1](https://arxiv.org/pdf/0912.1494)

**COMPUTED.** An independent finite-prime version uses integer arcs and enumerates each eligible slope and each offset. On a 36-site host of total weight 105 it tests 145 increasing rows, eliminates the three designated spacings 7, 14 and 2, and produces a cap of weight 49. Its exact lower bound is \(10084/505\). The finite-prime formula in the checker accounts for endpoints and constant modular rows. This check illustrates the construction. The all-size arguments above are paper proofs. [Python checker](../work/phase33_sparse_rows.py) · [Transcript](../work/phase33_sparse_rows.log)

    python work/phase33_sparse_rows.py

