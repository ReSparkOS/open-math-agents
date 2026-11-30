# Controlling all difference moments in near-extremal progression-free sets

**PROVED ON PAPER.** For every sufficiently large \(N\), let \(u_N=\log(N/r_3(N))\). There exist a prime \(2N<P<4N\) and an actual progression-free \(C\subset\mathbb F_P\) of density \(\alpha\), such that
\[
 u_N\le\log(1/\alpha)\le u_N+O(\sqrt{u_N}),\qquad
 \|R_C\|_{p}\le \exp(Kp)\quad\text{for every real }p\ge1.
 \tag{1}
\]
Here \(R_C(d)=|C\cap(C-d)|/(P\alpha^2)\), the norm uses the uniform probability measure on all \(P\) shifts, and \(K\) is absolute. One choice of \(C\) works for every \(p\). In particular the mean is one, and the proportion of shifts with \(R_C(d)\ge e^z\) is at most \(\exp(-z^2/(4K))\) for \(z\ge2K\), by Markov with \(p=z/(2K)\).

An upper bound for all prime caps satisfying the moment condition in (1) would therefore transfer to the integer extremal problem with the same leading logarithmic density deficit. An analogous result for caps with asymptotically minimal energy was proved separately. Below we can additionally make the energy excess at most an arbitrarily small **fixed** number, allowing \(K\) to depend on that number. Simultaneous \(o(1)\) energy excess with one universal moment constant remains open here. [Minimal-energy reduction and robust tags](Progression-free-sets-with-asymptotically-minimal-energy.md)

## One lifting step, simultaneously at every nonzero lag

Write \(Q\) for the ambient prime, \(M\) for a smaller prime, and \(U\subset\mathbb F_M\) for its \(h\) tags. Assume the tags are robust, meaning \(i+k-2j\in\{-1,0,1\}\) implies \(i=j=k\) in \(U\). Give tag \(j\) the cell \([j/M,(j+1)/M)\) in the circle. Trim distance \(2/Q\) at both ends and let \(I_j\) denote the remaining \(Q\)-grid sites. Our scales have \(Q/M\to\infty\).

Let \(S\subset\mathbb F_Q\) be a progression-free seed of density \(\tau\), and put \(\eta=1/\log M\). By averaging, restricting \(S\) to a translate of \([0,\lfloor\eta Q/100\rfloor)\) and translating back gives a short cap \(T\) of density \(s\gg\eta\tau\). Choose independent affine inverse images \(T_j=\{x:k_jx+v_j\in T\}\). The translations \(v_j\) are uniform and each \(k_j\) is uniform among the nonzero multipliers with \(\|k_j/Q\|_{\mathbb R/\mathbb Z}>\eta/25\). The permitted fraction is \(1-O(\eta)\). Each \(T_j\) forbids residuals \(+1,-1\) since their images have circle distance greater than twice the width of the short cap. The zero residual allows just the constant row.

The union \(C=\bigcup_{j\in U}(I_j\cap T_j)\) is robust. Indeed an ambient residual \(e=0,\pm1\) gives a tag residual represented by \(Me/Q-(r_x+r_z-2r_y)\), where \(r_x=Mx/Q-j_x\) and likewise for the other sites. Trimming makes its absolute value strictly less than two. All three tags coincide, and the affine image excludes the row unless it is constant.

Use the deterministic normalization \(a=sh/M\). Define
\[
 D_C(d)=\frac{|C\cap(C-d)|}{Q a^2},\qquad
 J_U(t)=(1-v)R_U(i)+vR_U(i+1),\quad Mt=i+v,\quad0\le v<1.
\]
Thus \(J_U\) is the normalized autocorrelation of the union of full circle cells. For every \(d\ne0\),
\[
 \mathbb E D_C(d)\le(1+O(\eta))\,[J_U(d/Q)+O(M^2/(hQ))].       \tag{2}
\]
At sites from different tags the two retention probabilities multiply. At distinct sites from the same tag, the probability before conditioning on the multiplier is \(s(sQ-1)/(Q-1)\le s^2\), by uniform sampling without replacement. Conditioning raises this upper bound by at most \(1+O(\eta)\). Replacing the trimmed grid overlap by the continuous full-cell overlap adds \(O(h/Q)\) to its unnormalized measure. This follows by rounding a uniform circle point down to the \(Q\)-grid and counting both sets of cell endpoints at distance \(O(1/Q)\). Multiplication by \((M/h)^2\) yields (2).

Resampling one tag changes \(D_C(d)\) by \(O(M/(h^2s^2))\): at most \(2|I_j|\) pair summands can change. It changes \(|C|/(Qa)\) by \(O(1/(hs))\). The expectation of the latter is \(1+O(M/Q)\). Bounded differences and a union bound now give, with positive probability,
\[
 ||C|/(Qa)-1|\le 2\eta,\qquad
 D_C(d)\le \mathbb E D_C(d)+\eta\quad(d\ne0),                    \tag{3}
\]
provided \(M/Q=o(\eta)\) and
\[
      \eta^2 h^3s^4/M^2\gg\log Q.                               \tag{4}
\]
Here and below the scale choices make the ratio in (4) tend to infinity. For the lag counts, the failure probability is at most \(Q\exp(-c\eta^2h^3s^4/M^2)\). For the size it is at most \(2\exp(-c\eta^2hs^2)\), and \(hs^2\ge h^3s^4/M^2\). Fix one realization satisfying (3).

Let \(\alpha_Q=|C|/Q\). As soon as \(M^2/(hQ)\le\eta\), equations (2) and (3) give \(R_C(d)\le(1+O(\eta))J_U(d/Q)+O(\eta)\) for all \(d\ne0\). For any \(p\ge1\), convexity bounds \(J_U^p\) by the linear interpolation of \(R_U^p\). Each mesh site's interpolation weight, averaged over the \(Q\)-point grid, is at most \(1/M+O(1/Q)\): its triangular hat has integral \(1/M\) and total variation two. Thus, using the triangle inequality and the exact value \(R_C(0)=1/\alpha_Q\), we obtain the simultaneous deterministic recurrence
\[
 \|R_C\|_p
 \le (1+C_0\eta)(1+C_0M/Q)^{1/p}\|R_U\|_p
          +C_0\eta+\alpha_Q^{-1}Q^{-1/p}.                       \tag{5}
\]
All constants \(C_0\) in this display can be chosen absolute, independently of \(p\).

## Building a family of dense robust tags

Start with robust tags of density \(\ge e^{-K_0\sqrt{\log Q}}\) on every sufficiently large prime \(Q\), available from the minimal-energy reduction. Enlarge \(K_0\) to handle the finitely many smaller primes using singletons. Separately, at each \(Q\) a progression-free seed of density \(\tau\ge e^{-K_0\sqrt{\log Q}}\) exists by embedding a Behrend-scale integer construction into the first quarter of the cycle. [Robust tag construction](Progression-free-sets-with-asymptotically-minimal-energy.md) · [Integer seed bound](https://arxiv.org/abs/2406.12290)

Fix \(K_1>3K_0+3\), then a sufficiently large absolute threshold \(Q_0\). For \(Q\le Q_0\) use the initial robust tags. For each prime \(Q>Q_0\), take a prime \(M\in[\exp((\log Q)^{3/4}),2\exp((\log Q)^{3/4})]\) and apply (3) using the already constructed tags on \(M\). Induction gives
\[
                  \alpha_Q\ge \exp(-K_1\sqrt{\log Q}).
 \tag{6}
\]
Indeed \(h\ge M e^{-K_1\sqrt{\log M}}\) by induction and \(s\gg\eta e^{-K_0\sqrt{\log Q}}\). Writing \(x=\log Q,\ y=\log M=x^{3/4}+O(1)\), the logarithm of the left side of (4) is at least
\[
       y-3K_1\sqrt y-4K_0\sqrt x-O(\log y).
\]
It is \((1-o(1))y\), so (4) holds. The errors \(M^2/(hQ)\) and \(M/Q\) are \(o(\eta)\). Finally (3) gives \(\log(1/\alpha_Q)\le K_0\sqrt x+K_1\sqrt y+O(\log y)\le K_1\sqrt x\). Taking \(Q_0\) large after \(K_1\) makes every induction step valid.

As one descends the chain of tag primes, consecutive logarithms \(x,y\) satisfy \(x\ge2y\) above the cutoff. Hence \(\sum\eta=\sum 1/y\) and \(\sum M/Q\) are bounded by absolute constants, uniformly in the starting prime. On iteration of (5) all the multiplicative factors consequently have bounded product, and the \(C_0\eta\) errors have bounded sum. A terminal prime has \(\|R\|_p\le Q_0\). The remaining sum of diagonal contributions is bounded, with (6), by
\[
 \sum_{x}\exp(K_1\sqrt x-x/p)
 \le \exp(K_1^2 p/2)\sum_x \exp(-x/(2p))
 \ll \exp(K_1^2 p/2)\,[1+\log(2+p)].
\]
The first inequality completes the square. In the last sum, \(O(1+\log(2+p))\) logarithms are at most \(2p\), and the remaining tail is bounded because the logarithms grow at least geometrically in increasing order. This proves \(\|R\|_p\le\exp(K_2p)\) for every \(p\ge1\) throughout the family, with an absolute \(K_2\). In particular the diagonal has been counted at **every** stage.

## Last step with the actual extremal input

Choose \(2N<P<4N\), and embed an integer extremizer from \([0,N)\) into \(\mathbb F_P\). This is an ordinary cyclic cap of density \(\sigma=e^{-t}\), \(t=u_N+O(1)\). Choose the final tag prime \(M\in[e^{10t},2e^{10t}]\). By Behrend, \(t=O(\sqrt{\log P})\) with an absolute constant. We also need \(t/\log\log P\to\infty\), which follows, for example, from Raghavan's Theorem 1.4. This lower bound on \(t\) justifies taking a union bound over all \(P\) shifts. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmtheorem1.4)

In (3) take the seed density \(\tau=\sigma\) and use the dense recursive tags at \(M\). The logarithm of the left side in (4) is at least \(6t-O(\sqrt t+\log(t+2))\), which exceeds \(\log\log P\) by a quantity tending to infinity. Both deterministic grid errors are \(o(\eta)\). Thus \(\alpha=(1+O(\eta))sh/M\ge\exp(-t-O(\sqrt t))\). Averaging an interval of length \(N\) over translates gives \(\alpha\le r_3(N)/N\). In the one remaining application of (5), the tags already have \(\|R_U\|_p\le e^{K_2p}\), and the diagonal is bounded by \(\exp(K_3\sqrt{\log P}-(\log P)/p)\le \exp(K_3^2p/4)\). This gives (1). The same construction works for an arbitrary input cap whenever \(t/\log\log P\to\infty\) and \(t\le K_3\sqrt{\log P}\); the moment constant then depends on \(K_3\).

## Optional fixed energy tolerance

Given \(\delta>0\), increase the finite cutoff \(Q_0\) and use the earlier asymptotically minimal-energy robust tags as the terminal sets. For chains starting above \(Q_0\), the terminal logarithm is at least \((\log Q_0)^{3/4}\). Such tags have \(\|R\|_2=1+o_{Q_0\to\infty}(1)\) uniformly on the possible terminal interval. The total \(\eta\) and grid errors in (5) are \(o_{Q_0\to\infty}(1)\), by geometric growth. At \(p=2\), the diagonal sum is also \(o_{Q_0\to\infty}(1)\) since \(K_1\sqrt{x}-x/2\le-x/4\) for large \(x\). The last extremal lift adds only \(o_{N\to\infty}(1)\) at \(p=2\). Choosing \(Q_0\) first therefore gives \(P E(C)/|C|^4=\|R_C\|_2^2\le1+\delta\) for all sufficiently large \(N\). The all-moment proof remains valid with a constant \(K_\delta\), because its bound for the terminal moment depends on this finite cutoff.
