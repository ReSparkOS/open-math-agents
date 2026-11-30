# The largest integer host with a bounded progression count

**PROVED ON PAPER.** Fix an integer progression length \(q\ge3\), an interval \([N]=\{0,\ldots,N-1\}\) with \(N\ge1\), an integer \(s\ge0\), and a real number \(t\ge0\). Write \(r_q(M)\) for the maximum size of a subset of \([M]\) containing no increasing \(q\)-term arithmetic progression. Define
\[
 g=1+s+t,\qquad M=\max\{1,\lfloor N/g\rfloor\}.
\]
Assign weights \(w(x)\in[0,1]\) to \([N]\), with total \(W=\sum_xw(x)\). Choose at most \(s\) exceptional positive integer spacings \(D\). Let \(T_D(w)\) be the sum over increasing \(q\)-term progressions with spacing outside \(D\) of the least weight in that progression. Let \(\Gamma_{\rm w}\) be the maximum of \(W/N\) over weights and exceptional spacings satisfying \(T_D(w)\le tW\), and define \(\Gamma_{\rm set}\) by restricting to indicator weights. Then
\[
 \boxed{\quad
 \frac14\frac{r_q(M)}M
 \ \le\ \Gamma_{\rm set}
 \ \le\ \Gamma_{\rm w}
 \ \le\ \frac{16}{3}\frac{r_q(M)}M .
 \quad} \tag{1}
\]
The constants are independent of \(q,N,s,t\). The lower construction chooses its exceptional spacings and meets the stronger budget of at most \(t\) nonexceptional progressions beginning at each site. The upper inequality holds for every choice of the exceptional spacings. Both statements allow \(s=0\), fractional \(t\), and \(q>N\).

## Restricting a long host to a shorter interval

For every positive integer \(m\le N/g\), take a prime \(2N<P<4N\) by Bertrand's postulate. Embed the host in \(\mathbb F_P\), extending its weight by zero. Any modular \(q\)-term progression of positive-weight sites, with nonzero step, is an ordinary integer progression in one of its two orientations. Indeed, each consecutive triple has integer midpoint discrepancy of magnitude at most \(2(N-1)<P\). Every such discrepancy is zero, so the successive integer differences are equal.

For each fixed positive spacing, charge its rows to their starting points. Each start supports at most one row of this spacing, of charge at most its weight. The total charge of all increasing rows, including exceptions, is therefore at most \((s+t)W\).

Sample the indices \(j\in[m]\) by \(j\mapsto a+bj\bmod P\), for uniform \(a\in\mathbb F_P\), independently uniform \(b\in\mathbb F_P^\times\). The expected sampled weight is \(mW/P\). There are
\[
 Q_{m,q}=\sum_{d=1}^{\lfloor(m-1)/(q-1)\rfloor}(m-(q-1)d)
 \ \le\ Q_{m,3}=\lfloor(m-1)^2/4\rfloor
\]
increasing index progressions. For each such index row and each increasing physical host row, exactly two affine maps send one to the other as progressions, one per orientation. Their slopes exist uniquely because the index spacing is invertible. The expected total charge of surviving index rows is at most
\[
 \frac{2Q_{m,q}(s+t)W}{P(P-1)}.
\]
Take all positive-weight indices and remove the union of one cheapest site from every surviving row. The deletion costs at most the sum of the row charges and leaves a \(q\)-term-progression-free set. When \(W>0\), the expected loss relative to \(mW/P\) is at most \(m(s+t)/(2(P-1))\le1/4\). Its remaining weight is at most its cardinality. Thus \(r_q(m)/m\ge 3W/(4P)\ge3W/(16N)\). For \(M\ge2\) take \(m=M\); for \(M=1\) the upper bound follows from \(W\le N\).

One may condition on \(bk\notin\pm D\bmod P\) for every \(1\le k\le\lfloor(m-1)/(q-1)\rfloor\). This excludes at most \(sm\) slopes and leaves the offset uniform. If \(sm<P-1\), the conditional expected row charge is at most \(2Q_{m,q}T_D(w)/(P(P-1-sm))\).

For \(q=3\), averaging over affine copies of a shorter progression is the quantitative Varnavides argument in Croot's Lemma 1. Croot and Sisask give an interval version in Lemma 3.1. Here the weighted deletion estimate and the block construction give both sides of (1) at the same length. [Croot, Lemma 1](https://ecroot.math.gatech.edu/fpstructure2.pdf) · [Croot–Sisask, Lemma 3.1](https://ecroot.math.gatech.edu/noniterativeroth3.pdf)

## A set attaining the scale

Let \(L=\min(N,\lfloor g\rfloor)\). If \(g\le N\), then \(g/2\le L\le g\) and \(N/(2g)\le M\le N/g\); hence \(N/4\le LM\le N\). If \(g>N\), then \(L=N\), \(M=1\) and \(LM=N\). Choose a maximum \(q\)-term-progression-free set \(C\subset[M]\) and form the disjoint union of blocks
\[
 H_*=\{2Lc+i:c\in C,\ 0\le i<L\}\subset[2LM],\qquad |H_*|=Lr_q(M).
\]
For a progression \(2Lc_j+i_j\) in \(H_*\), each consecutive triple of low digits has midpoint discrepancy of magnitude at most \(2(L-1)<2L\). It follows that the coarse digits \(c_j\) have zero consecutive midpoint discrepancies. They form a \(q\)-term progression in \(C\), which must be constant (reverse the order if the step is negative). Every progression in \(H_*\) therefore lies in one block. Exclude spacings \(1,\ldots,s\). At each starting point, the remaining number of progressions is at most
\[
 \max\{0,\lfloor(L-1)/(q-1)\rfloor-s\}\le t
\]
since \(L-1\le s+t\). This bound persists under restriction and translation.

If \(2LM\le N\), keep the entire set. Its density is \((LM/N)r_q(M)/M\ge r_q(M)/(4M)\). If \(2LM>N\), split \(H_*\) at \(N\). Both pieces fit in \([N]\) after translating the right piece by \(-N\), since \(2LM\le2N\). Keep the larger piece. Its density is at least \((LM/(2N))r_q(M)/M\ge r_q(M)/(4M)\). This proves (1).

## Consequence for lower-bound exponents

**PROVED ON PAPER.** Fix \(q\ge3\). Suppose every sufficiently large \(N\) has a host as above with
\[
 W_N/N\ge2^{-(u+o(1))(\log_2 N)^a},
 \qquad 1+s_N+t_N\le N^{\sigma+o(1)},\qquad a>0,\ u\ge0,\ 0\le\sigma<1.
\]
Then
\[
 \limsup_{m\to\infty}\frac{\log_2(m/r_q(m))}{(\log_2 m)^a}
 \le\frac{u}{(1-\sigma)^a}.
\]
Given \(\sigma<\tau<1\) and a large target \(m\), take \(N=\lceil(2m)^{1/(1-\tau)}\rceil\). The budget is then at most \(N^\tau\) in the sense \(1+s_N+t_N\le N^\tau\), so the restriction applies at \(m\). Its constant loss disappears on the displayed scale. Let \(\tau\downarrow\sigma\). For \(0<a<1,\ 0<\sigma<1,\ u>0\), the resulting coefficient is strictly smaller than \(u/(1-\sigma^a)\). The proof requires hosts at the selected larger lengths. The two-sided comparison by itself supplies no new numerical estimate for \(r_q\).

**COMPUTED.** For \(q=3,4,5,7,13\), the standard-library verifier tested all 8,190 indicator hosts at lengths 1 through 12 for each \(q\). It checked the exact optima and block constructions for 1,743 budget profiles and counted 431,262 affine maps in 3,399 weighted cases. [Verifier](../work/phase33_short_restriction.py) · [Run transcript](../work/phase33_short_restriction.log)
