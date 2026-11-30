# The two sifted endpoints can require quartic logarithmic cost

**Verdict: REFUTED ON PAPER.** Let \(u=1+\log(1/\alpha)\). On some genuine low-progression inputs to Raghavan's Proposition 4.2, **every** choice of endpoints satisfying Lemma 4.5 has
\[
              \log(2/\beta_1)\log(2/\beta_2)\ \ge c u^4,             \tag{1}
\]
where \(\beta_i\) are their relative densities in the permitted supports. The proposed bound was \(O(u^3)\). The example has progressions but fewer than the proposition's count threshold. It also permits a separate direct density increment of small rank. The counterexample concerns the sifting mechanism, and the cubic-rank conclusion for the original set remains open. [Raghavan, Proposition 4.2 and Lemma 4.5](https://arxiv.org/html/2603.27045v3#S4)

## The input and the progression threshold

Let \(m\) tend to infinity, \(D=m^3\), and put \(V=\prod_{j=1}^D\mathbb Z/p_j\) for distinct primes \(p_j\ge11\). Write \(Q=|V|\ge11^D\). Put \(\phi_j(x)=2\cos(2\pi x_j/p_j)+2\cos(4\pi x_j/p_j)\), \(\Psi=\sum_j\phi_j\), and \(F=\prod_j(1-\phi_j/m)\). Use uniform probability on each group and natural logarithms. The four frequencies \(\pm1,\pm2\) give mean zero and mean square four. Fourier orthogonality gives
\[
 \mathbb EF=1,\quad \mathbb EF^2=(1+4/m^2)^D\le e^{4m},
 \quad \Lambda_3(F)=(1-2/m^3)^D\longrightarrow e^{-2}<1/4.
\]
Here \(\Lambda_3(F)=\mathbb E_{x,d}F(x-d)F(x)F(x+d)\); among the four nonconstant modes only \(\xi=\pm1\) have \(-2\xi\) in the same list. The difference correlation is
\[
 R_F(t)=\mathbb E_x F(x)F(x+t)=\prod_j(1+\phi_j(t)/m^2),\qquad
 \log R_F(t)=m^{-2}\Psi(t)+O(1/m).
\]

For completeness, these estimates hold in the needed one-sided forms for an actual set. Retain sites independently with probabilities \(s F'(x)\), \(s=e^{-100m}\), \(F'=\min(F,e^{50m})\). Then \(0\le F'\le F\) and \(\mathbb E(F-F')\le e^{-46m}\). Bounded differences, with sensitivities \(1/Q,2/Q,3/Q\), gives deviations at most \(Q^{-1/4}\) for the density, each raw difference correlation and the raw progression density simultaneously, with probability tending to one. The failure probability for any one test is at most \(2\exp(-2\sqrt Q/9)\). At nonzero shifts the two sites are distinct. Nonconstant three-term progressions use distinct sites, and the diagonal contribution to the expected raw count is at most \(s/Q\). Thus there is a set \(E\) with density \(\alpha=(1+o(1))s\), normalized progression count at most \(e^{-2}+o(1)\), and
\[
                 \log R_E(t)\le m^{-2}\Psi(t)+o(1)\quad(t\ne0),       \tag{2}
\]
with \(\log 0=-\infty\) and \(R_E(t)=Q|E\cap(E+t)|/|E|^2\). Indeed \(R_F(t)\ge(1-4/m^2)^D\), so even the *relative* rounding error off zero tends uniformly to zero. These sets do contain proper progressions: every site retention probability is at least \(s(1-4/m)^D=e^{-O(m^2)}\). The expected nonconstant raw progression density is therefore at least \((1-1/Q)e^{-O(m^2)}\), larger than the concentration error and the diagonal contribution by a factor tending to infinity. In particular \(u=100m+O(1)\). This is the earlier cubic model, with the weaker one-sided estimates needed here. [Cyclic endpoint construction](Cyclic-endpoint-model-with-a-progression-deficit.md)

## A proper rank-one local input

Work in \(G=V\times\mathbb Z/3\), an odd cyclic group of order \(N=3Q\). Use the character on the last factor and chord radius \(1/4\). Its Bohr set \(B=V\times\{0\}\) is regular of rank one. Every authorized downward radius dilation on the same frequency set is \(B\); also \(2\cdot B=B\). In the actual proof of Proposition 4.2, take \(A=E\times\{0\}\). The number of ordered progressions is at most \((e^{-2}+o(1))\alpha^3Q^2\), strictly below its first alternative \(\alpha^3N^2\mu(B^1)\mu(B^2)/4=\alpha^3Q^2/4\).

The early increments of Lemma A.8 on these given dilates are impossible: a translate sees density zero or exactly \(\alpha\). Lemma 4.4(2) is also impossible, since convolution with the subgroup Haar density has maximum exactly \(\mu(B)^{-1}\), below the required \(2\mu(B)^{-1}\). Its progression alternative fails by the same count, so the paper's proof reaches Lemma 4.5. Every admissible choice of the early translate makes \(A'\) a translate of \(A\) in \(B\). The restrictions \(B^5=(B^3)_\delta\) and \(B^6\subseteq_{c/d} B^5\) of Lemma 4.5 therefore force the underlying supports to be \(B\) and a coset of \(B\). Definition 4.1 of the paper specifies the same-frequency dilation convention. A translated coset outside \(B\) has zero success since the correlation vanishes there. In \(B\) the normalized correlation in the ambient group is \(3R_E\), and the factor three cancels with \(\mu(B^1)^{-1}\).

Consequently, independent uniform choices \(X,Y\) from the endpoint sets, now regarded as subsets of \(V\) of ordinary densities \(\beta_1,\beta_2\), must satisfy
\[
       \Pr\{R_E(X-Y)\ge (1-2^{-10})(1+2^{-7})\}\ge 1-2^{-12}.       \tag{3}
\]
This uses the **minimum** allowed sifted gain, so it covers all larger choices of gain simultaneously.

## Why every independent pair is expensive

Here is a product-group proof allowing arbitrarily unequal endpoint sizes. Put \(k=\log(2/\beta_1)\), \(l=\log(2/\beta_2)\). For \(0<w,v\le1/4,\ \lambda=wv\),
\[
 \Pr\{\Psi(X-Y)\ge h\}
 \le \exp[-\lambda h+16D\lambda^2+8w^2 k+8v^2l].                 \tag{4}
\]
To check (4), use the probability kernel \(K_w=1+w\phi\) on each prime coordinate. For a mean-one density \(f\), each nonzero Fourier coefficient has magnitude at most \(\|f-1\|_1\), whose square is at most \(2\mathbb E(f\log f)\) by Pinsker's inequality. Hence \(\log\|K_w*f\|_2\le4w^2\mathbb E(f\log f)\le\log\|f\|_{1+8w^2}\), the last step by Jensen. Positivity, homogeneity and the integral Minkowski inequality tensorize this contraction across all \(D\) coordinates. Write \(Q_w=\prod_j(1+w\phi_j)\). Orthogonality gives \(Q_w*Q_v=Q_\lambda\). Also \(e^{\lambda\Psi}\le e^{16D\lambda^2}Q_\lambda\), by \(\log(1+z)\ge z-z^2\) for \(|z|\le1/2\). Apply Markov, convolution, and Cauchy–Schwarz to the two smoothed endpoint densities. Their original \(L^{1+8w^2}\) and \(L^{1+8v^2}\) norms are bounded by \(\exp(8w^2k)\) and \(\exp(8v^2l)\), respectively. This proves (4). [Detailed kernel estimate and its separate prime-cycle transfer](Hypercontractive-sifting-on-prime-cycles.md)

Take \(a=1/512\). The logarithm of the threshold in (3) is greater than \(a\), since the threshold is \(1+895/131072\) and \(\log(1+x)\ge x/(1+x)\). For large \(m\), (2) forces \(\Psi(X-Y)\ge a m^2\) on success off the diagonal. Put \(L=\sqrt{kl}\), \(\delta=a/2048\), and suppose \(L\le\delta m^2\). Choose
\[
 \lambda=\min\!\left(\frac{a}{64m},\frac{\min(k,l)}{32L}\right),
 \qquad w^2=\lambda\sqrt{l/k},\qquad v^2=\lambda\sqrt{k/l}.
\]
Both squared kernel parameters are at most \(1/32\). In (4), \(16D\lambda^2\le(a/4)\lambda m^2\) and the two remaining positive terms sum to \(16\lambda L\le(a/128)\lambda m^2\). Thus off-diagonal success has probability at most \(\exp(-a\lambda m^2/2)\). Because \(\min(k,l)\ge\log 2\), for all sufficiently large \(m\) the exponent is at most \(-a\log 2/(64\delta)=-32\log 2\). The probability of \(X=Y\) is at most \(e^{\min(k,l)}/Q\le e^{\delta m^2}/Q=o(1)\). The resulting success probability at most \(2^{-32}+o(1)\) contradicts (3). This proves (1), without needing the endpoint density floors or the self-energy bounds.

The counterexample reaches the sifting branch even though the original set has other inexpensive Bohr increments. The existing model has a direct gain on the first \(O(m)\) coordinate characters at constant radius. Requiring a small product of endpoint costs at every such branch was therefore strictly stronger than the desired rank saving. [Direct gain in this model](Hypercontractive-sifting-on-prime-cycles.md)

**LEAN-CHECKED, limited scope.** Six finite or scalar checks cover the thresholds, the eventual domination of a cubic budget by a quartic cost, the product correlation identity and a normalized correlation bound. The random set construction, its hypercontractive estimate, and the full refutation above were checked on paper. [Lean file](CubicSiftingCounterexampleChecks.lean) · [Axiom reports](../work/phase53_cubic_lean.log)
