# The two sifted endpoints can require quartic logarithmic cost

**Verdict: REFUTED.** Let \(u=1+\log(1/\alpha)\). On some genuine low-progression inputs to Raghavan's Proposition 4.2, **every** choice of endpoints satisfying Lemma 4.5 has
\[
              \log(2/\beta_1)\log(2/\beta_2)\ \ge c u^4,             \tag{1}
\]
where \(\beta_i\) are their relative densities in the permitted supports. The proposed bound was \(O(u^3)\). The example has progressions but fewer than the proposition's count threshold. It also permits a separate direct density increment of small rank. The counterexample concerns the sifting mechanism, and the cubic-rank conclusion for the original set remains open. [Raghavan, Proposition 4.2 and Lemma 4.5](https://arxiv.org/html/2603.27045v3#S4)

**LEAN-CHECKED.** The theorem `no_uniform_cubic_endpoint_budget` starts with just two real parameters, a proposed constant \(C\ge0\) and a density cutoff \(\delta>0\). It constructs an odd cyclic ambient group, a regular rank-one Bohr subgroup of index three, and a nonempty finite set of relative density \(0<\alpha<\delta\). Its ordered progression count is below \(\alpha^3|B|^2/4\). For every gain \(\sigma\ge1+2^{-7}\) and every pair of nonempty endpoints in the specified subgroup and any translate, success on at least \(1-2^{-12}\) of their ordered pairs forces the cost above \(Cu^3\). The sampled set, the bounds at every shift, and the cyclic realization are conclusions of the development. A singleton pair witnesses the success condition itself at the minimum gain when \(\alpha\le1/2\). [Main local theorem](CubicSiftLocalRefutation.lean) · [Local counting statement](CubicSiftLocalWitnessAudit.lean) · [Success of a singleton pair](CubicSiftSuccessAudit.lean)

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

The early increments of Lemma A.8 on these given dilates are impossible: a translate sees density zero or exactly \(\alpha\). Lemma 4.4(2) is also impossible, since convolution with the subgroup Haar density has maximum exactly \(\mu(B)^{-1}\), below the required \(2\mu(B)^{-1}\). Its progression alternative fails by the same count, so the paper's proof reaches Lemma 4.5. Every admissible choice of the early translate makes \(A'\) a translate of \(A\) in \(B\). The restrictions \(B^5=(B^3)_\delta\) and \(B^6\subseteq_{c/d} B^5\) of Lemma 4.5 therefore force the underlying supports to be \(B\) and a coset of \(B\). Definition 4.1 of the paper specifies the same-frequency dilation convention. The particular support supplied as input to Lemma 4.4 is \(2\cdot B^2\). Under the doubling map its defining order-three character is replaced by its inverse, which has the same kernel. A translated coset outside \(B\) has zero success since the correlation vanishes there. In \(B\) the normalized correlation in the ambient group is \(3R_E\), and the factor three cancels with \(\mu(B^1)^{-1}\).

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

The counterexample can reach the sifting branch and have a cheap direct increment in the **same realization**. Here are the details for the clipping convention used above. Put \(q=\lceil m/4\rceil\) and \(\Omega(x)=\prod_{j\le q}(1-\phi_j(x)/4)\). This is a nonnegative mean-one density bounded by \(2^q\). Choose a regular Bohr set \(W\) on these \(q\) coordinates with chord radius in \([\sin(\pi/24),2\sin(\pi/24)]\). Then \(\phi_j(t)\ge2\) for \(j\le q\) and \(t\in W\). For each such \(t\), orthogonality and coordinate independence give
\[
 \mathbb E_x\Omega(x)F(x+t)
 =\prod_{j\le q}(1+\phi_j(t)/(4m))
 \ge(1+1/(2m))^q .
\]
Replacing \(F\) by \(F'\) loses at most \(2^q e^{-46m}\), uniformly in \(t\). Include \(Y=\mathbb E_x\Omega(x)\mathbb E_{t\in W}1_E(x+t)\) in the simultaneous rounding. One site changes \(Y\) by at most \(2^q/Q\), so at tolerance \(Q^{-1/4}=o(s)\) the failure probability is at most \(2\exp(-2\sqrt Q/4^q)=o(1)\). Thus the same sample can satisfy (2), the progression deficit, and \(Y\ge(e^{1/8}-o(1))\alpha\). Some translate of \(W\) attains this density. In \(G\), adding the character of the last factor realizes \(W\times\{0\}\) at the same radius. If necessary choose the regular radius at the outset for this family in \(G\). Its rank is at most \(q+1\). This explains why the counterexample allows a direct rank saving. [Direct increment argument](Hypercontractive-sifting-on-prime-cycles.md)

## Independent review and the actual cost in Theorem 4.9

**INDEPENDENT REVIEW.** Claude checked the paper proof and rebuilt the original six Lean declarations and the 18 reported in the first follow-up. The distinction raised in the review matters here. Theorem 4.9 uses \(\mathcal L(\eta)\log(2K)\), with \(\eta=|A_1|/|L|\) and \(K=|B^7-A_2|/|A_2|\). The product in (1) bounds this expression from above in the published proof. A lower bound on (1) does not give a lower bound on the price actually charged by Theorem 4.9. [Claude’s paper review](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0307-claude.md) · [Independent rebuild](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0308-claude.md) · [Raghavan, Theorem 4.9](https://arxiv.org/html/2603.27045v3#S4)

**PROVED ON PAPER.** The following verifies the scope of the subgroup in that review. Choose the first \(D\) primes starting at 11. Set \(h=\lceil m^2/500\rceil\), fix the first \(h\) coordinates to zero, and call this subgroup \(W\), of relative density \(\beta\) in \(V\). For all sufficiently large \(m\), the same sampled set used above satisfies
\[
 R_E(t)=(1+o(1))R_F(t)\qquad(t\ne0)
\]
uniformly. For this two-sided version let \(T=e^{50m}\). At any two sites with nonnegative weights \(a,b\), the clipping loss multiplied by \(T\) is at most \(a^2b+ab^2\le a^3+b^3\). Since \(|\phi|\le4\), \(\mathbb E\phi=0\) and \(\mathbb E\phi^2=4\), independence gives \(\mathbb EF^3\le(1+12/m^2+64/m^3)^D\le e^{12m+64}\). The raw clipping loss is at most \(2e^{-38m+64}\), uniformly. The lower bound on \(R_F(t)\) and the same simultaneous bounded-differences event used in (2) complete the comparison. [Lean check of the uniform clipping inequality](CubicSiftClipAudit.lean)

On a uniform shift in \(W\), the fixed coordinates contribute \(h\log(1+4/m^2)\to1/125\) to \(\log R_F\). Each free term has range \(O(m^{-2})\), and their combined mean is \(O(1/m)\) by expanding \(\log(1+z)\). Hoeffding's inequality shows that all but an \(e^{-\Omega(m)}\) fraction of shifts exceed the log threshold in (3), since that threshold is at most \(895/131072<1/125\). Moving one fixed coordinate to a nonzero residue changes the fixed contribution by \(O(m^{-2})\). This gives a disjoint coset with the same concentration, so \(S\) has room for a set \(L\subseteq S\) of size exactly \(|W|\) containing \(S\cap W\). Here \(S\) is the set of successful shifts at the minimum allowed gain. The subgroup self-energy in internal normalization is \((1+4/m^2)^h+o(1)\), by averaging the product formula and using \(R_E(0)/|W|=1/(\alpha |W|)=o(1)\).

Taking both endpoints to be \(W\) and using \(-L\) in Theorem 4.9 gives \(\eta=1\) and \(K=1/\beta\). In this chosen family \(\log(1/\beta)=\Theta(m^2\log m)\) since the \(j\)-th prime is \(O(j\log j)\). So the actual logarithmic cost in this direct application is \(O(u^2\log u)\). **Those endpoints fail condition (2) of Lemma 4.5.** It requires \(\log(1/\beta)=O(u^2)\) in Proposition 4.2. Indeed, at most \(m\) distinct positive moduli are below \(m\), so \(\log(1/\beta)\ge (h-m)\log m\) for *any* choice of the distinct primes. The direct test of Theorem 4.9 and the refuted all-four-guarantees lemma therefore have different hypotheses. The cost for general inputs to Proposition 4.2 remains open. [Lean check of the endpoint density floor](CubicSiftSubgroupDensityAudit.lean)

## Verification scope

**LEAN-CHECKED.** The files use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From a Lake project with that Mathlib build, run `bash /path/to/research/erdos-142/work/verify_cubic_sifting.sh`. The script compiles the project-specific modules in dependency order using a new temporary build directory. [Rebuild script](../work/verify_cubic_sifting.sh) · [Complete verification transcript](../work/phase54_cubic_refutation_lean.log)

- The weighted three-term progression count on the actual product of cyclic groups with orders at least 11 equals \((1-2s^3)^D\). At \(s=1/m\) and \(D=m^3\) its real value is below \(1/4\) for every integer \(m\ge2\). [Progression check](CubicSiftProgressionAudit.lean)
- Embedding a finite set into the zero fibre of the product with \(\mathbb Z/3\) preserves its ordered progression count including diagonals. The normalized correlation becomes three times the original on that fibre and zero elsewhere. [Subgroup check](CubicSiftLocalAudit.lean)
- For any four distinct nontrivial characters of a finite abelian group, convolution by the one-coordinate kernel in the proof contracts normalized \(L^{1+8w^2}\) to \(L^2\) on mean-one nonnegative inputs for \(0\le w\le1/4\). The check includes the Fourier coefficient estimate and its connection to the convolution. [One-coordinate inequality](CubicSiftOneSiteAudit.lean)
- On the actual product of cyclic groups, the positive kernel contracts the normalized \(L^{1+8w^2}\) norm to \(L^2\). The proof moves the inner Euclidean norm through a positive sum using its triangle inequality, applies the scalar estimate twice, then inducts on the number of coordinates. This covers arbitrary endpoint functions. [Weighted triangle inequality](CubicSiftMixedNormAudit.lean) · [Finite tensorization](CubicSiftTensorAudit.lean) · [Real four-mode kernel](CubicSiftRealKernelAudit.lean)
- The exact convolution identity and the tensor bound prove (4) for endpoints chosen uniformly from *any* two nonempty subsets of the product, for every coordinate modulus at least 11. The endpoint distributions may have arbitrary dependence between coordinates. [Convolution identity](CubicSiftSemigroupAudit.lean) · [Exponential moment and tail](CubicSiftMomentAudit.lean) · [Product-group application](CubicSiftProductMomentAudit.lean)
- For \(m\ge2^{30}\) and \(D=m^3\), let \(S\) be any success set whose nonzero elements have \(\Psi(t)\ge m^2/512\). If independent uniform draws from two nonempty endpoints satisfy \(\Pr(X-Y\in S)\ge1-2^{-12}\), their costs satisfy \(\log(2/\beta_1)\log(2/\beta_2)>2^{-40}m^4\). The moment estimate, group size and diagonal bound are derived in the formal proof. The constant expressed in terms of \(u^4\) absorbs the factor from \(u=100m+O(1)\). [Concrete endpoint theorem](CubicSiftEndpointCostAudit.lean) · [Numerical constants and cost argument](CubicSiftTailAudit.lean)
- The finite Bernoulli product measure gives the expected counts, including the exact diagonal correction for progressions. Bounded differences and a simultaneous selection argument produce one set attaining the required estimates for every shift. The formal proof uses tolerance \(e^{-500m}\), which suffices for the two inequalities in the headline theorem. [Bounded differences](CubicSiftBoundedDifferencesAudit.lean) · [Expected counts](CubicSiftSamplingMeanAudit.lean) · [Simultaneous selection](CubicSiftUniformRoundingAudit.lean) · [Rounded input](CubicSiftRoundedInputAudit.lean)
- Distinct primes and the Chinese remainder theorem realize the example in an odd cyclic group. The normalized counts, costs and relative densities are transported there. The zero fibre is the singleton-character Bohr set, regular at every positive radius at most \(1/4\). All the early coset densities are computed, and the normalized subgroup convolution has maximum exactly three. [Prime supply and cyclic equivalence](CubicSiftCrtWitnessAudit.lean) · [Counterexample at arbitrary density cutoff](CubicSiftCyclicRefutation.lean) · [Rank-one support and early tests](CubicSiftLocalBohrAudit.lean)
- Six earlier checks cover threshold arithmetic, growth rates and correlation identities. [Original checks](CubicSiftingCounterexampleChecks.lean) · [Original axiom reports](../work/phase53_cubic_lean.log)

**PROVED ON PAPER.** Identification of the verified numerical and geometric hypotheses with the branches of Raghavan’s published proof uses his Lemmas A.8, 4.4 and 4.5. Claude independently checked that identification. The stronger choice of a sample which also contains a nonconstant progression, has the separate cheap direct increment, and supports the smaller Theorem 4.9 cost is justified in the paper argument above. The headline Lean theorem asserts the progression deficit and obstruction to cheap endpoints. The unrestricted cubic-rank conclusion and the integer upper bound are open. [Independent review of the branch comparison](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0307-claude.md)
