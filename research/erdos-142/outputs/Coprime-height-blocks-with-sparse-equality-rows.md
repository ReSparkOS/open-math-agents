# Finite height blocks may keep sparse families of equal-height rows

**PROVED ON PAPER.** Let \(m_1,\ldots,m_k\) be pairwise coprime. On \(S_i\subseteq\mathbb Z/m_i\mathbb Z\) take an integer height \(0\le h_i\le H_i\). A local row is specified by a middle \(y\) and a step \(d\), with \(y,y-d,y+d\in S_i\). Its gap is \(g_i(y,d)=h_i(y-d)+h_i(y+d)-2h_i(y)\). Include \(d=0\) in the local count. Suppose first that every gap is nonnegative and write
\[
 L=1+\sum_i H_i,\quad S=\prod_i|S_i|,\quad Q=\prod_i m_i,\quad
 D=\prod_i \frac{\#\{(y,d):g_i(y,d)=0\}}{|S_i|}.
\]
There is an ordinary integer host \(B\subset [0,Q)\) with
\[
 |B|\ge S/(2L),\qquad T(B)/|B|\le 2D, \tag{1}
\]
where \(T(B)\) counts increasing three-term progressions. In particular with \(K=\lceil 2D\rceil\),
\[
 r_3(Q)\ge (7/64)\frac SL \frac{r_3(K)}K. \tag{2}
\]
A factor of two in density suffices to restrict this conclusion to any smaller integer interval length, by partitioning \([0,Q)\) into at most \(\lceil Q/N\rceil\) intervals. These results permit significant finite obstructions to strict height admissibility.

**Proof.** Apply the Chinese remainder identification and split the product into levels of the total height. The total number of sites is \(S\). An ordinary progression within one level projects to a row in each factor. The sum of its gaps is zero, so each gap vanishes. Distinct increasing rows determine distinct product choices of middle and oriented positive spacing modulo \(Q\). Summed over the levels, their number is at most \(SD\). Levels with more than \(2D\) rows per site contain at most half the mass. At least \(S/(2L)\) sites occur on a single remaining level. This proves (1), and the within-host extraction theorem gives (2). That theorem returns a cap in the ordinary interval. The partition argument for a smaller interval requires no circular translation of that extracted cap. [Within-host extraction](Progression-free-subsets-at-the-average-row-count.md)

**PROVED ON PAPER.** There is also a version allowing negative integer gaps. For any single \(\lambda>0\) replace \(D\) above by
\[
 \prod_i |S_i|^{-1}\!\sum_{y,d:\ y,y\pm d\in S_i}\exp(-\lambda g_i(y,d)).
\]
On a product row staying in one level the product of the exponential weights is exactly one, even when the individual gaps have opposite signs. Summing the positive weights over all product rows proves the same upper bound on the total within-level count. Formulae (1) and (2) follow. For nonnegative gaps taking \(\lambda\to\infty\) recovers the zero-row count, including ties of positive multiplicity. The finite sum is directly checkable with rational arithmetic using base 2 and integral heights.

## Criterion at the true integer scale

Suppose for every sufficiently large \(M\) there are at least \((\log M)^2\) pairwise coprime moduli in \([M,2M]\), with site density at least \(\theta>0\) and height caps at most \(M^{\gamma+o(1)}\) for \(\gamma>0\), uniformly. Suppose each block's *average* number of zero steps per middle, or its exponential test above at a common \(\lambda\) for that family, is at most \(M^{\delta+o(1)}\) for fixed \(0\le\delta<1\). Then
\[
 \limsup_{N\to\infty}\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}
       \le 2\sqrt{\frac{\gamma\log_2(1/\theta)}{1-\delta}}. \tag{3}
\]
Here \(0<\theta<1\). In particular, subpolynomially many equal rows per middle cost nothing in the *leading* coefficient. The count may be unbounded as the moduli increase.

To see this for ordinary hosts of every large length \(X\), choose \(\log_2 M\sim\sqrt{\log_2(1/\theta)\log_2 X/\gamma}\) and \(k=\lceil\log X/\log M\rceil\). Then \(X\le Q\) and \(\log Q=(1+o(1))\log X\). The level in (1) has density at least \(2^{-(2\sqrt{\gamma\log_2(1/\theta)}+o(1))\sqrt{\log_2 X}}\), with at most \(Q^{\delta+o(1)}\) rows per site. To restrict a *host* to length \(X\), partition it into \(\lceil Q/X\rceil\) intervals: after discarding intervals with more than twice its original average row count per site, at least half of its mass remains on good intervals. One such interval has at least \(|B|/(2\lceil Q/X\rceil)\) sites and fits in \([0,X)\) by translation. Thus the same density exponent and budget hold at every \(X\). The short-affine-interval theorem then gives (3). [Comparison at the effective interval length](Sharp-integer-host-density-at-a-given-progression-budget.md) · [Original strict CRT height criterion](Coprime-height-constructions.md)

**COMPUTED.** The example uses moduli \(33,65,119\), cores \(11,13,17\), and kernel sizes \(3,5,7\). Keep the points whose core residue belongs to the lower half-interval, and square that residue for the height. The three blocks have 18, 35 and 63 sites. Each contains an entire odd kernel orbit, on which any proposed strict height fails at its maximum. Their weak squared heights have exactly 3, 5 and 7 equality steps per middle. The height-41 level has 1,365 sites in an interval of length 255,255. Here the remaining steps are all multiples of \(11\cdot13\cdot17\). Keeping an explicit ordinary ternary cap in the quotient gives 312 sites verified to have no increasing three-term progression. This illustrates (1) and a structured way to thin its residual rows. It supplies no improved asymptotic bound by itself. [Exact checker](../work/phase34_residual_crt.py) · [Transcript](../work/phase34_residual_crt.log)

