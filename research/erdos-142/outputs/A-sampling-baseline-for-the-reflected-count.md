# A sampling baseline for the reflected count

**PROVED ON PAPER.** Let \(A\subset I=\{0,\ldots,N-1\}\) be progression-free, and put \(n=|A|=\alpha N\). For each lower density \(\alpha_0>0\) and positive integer \(L\), if \(\alpha\ge\alpha_0\) and \(N\) is sufficiently large in terms of \(\alpha_0,L\), some arithmetic progression of length \(2L+1\) has density of \(A\) strictly greater than \(\alpha(1+\alpha/64)\). We count the entire progression in its denominator, even if it extends beyond \(I\).

This yields the qualitative statements \(r_3(N)/N\to0\) and \(T(n)/n^2\to0\). The sampling argument is an application of the established Croot–Sisask method, whose authors already proved Roth's theorem by almost-periodicity. We give the argument in the reflected-count variables so the specific input missing from the propagation-only approach can be compared directly. [Croot and Sisask, *A probabilistic technique for finding almost-periods of convolutions*](https://arxiv.org/abs/1003.2978)

## Finding one usable integer step

Write \(F(b)=n^{-1}\sum_{c\in A}1_A(2c-b)\). All norms below use counting measure on the integers. For each \(b\in A\), the cap condition gives \(F(b)=1/n\).

Sample an ordered tuple \(c_1,\dots,c_k\) independently and uniformly from \(A\). Let \(H(b)=k^{-1}\sum_i1_A(2c_i-b)\). Independence gives

\[
 \mathbb E\|H-F\|_2^2
 =\frac{1}{k}\sum_b F(b)(1-F(b))
 =\frac{n-\|F\|_2^2}{k}\le\frac nk.
\]

At least half the tuples have squared error at most \(2n/k\). Sort the good tuples into classes by the ordered vector \((2c_i-2c_1)_{i=2}^k\). At most \((4N)^{k-1}\) classes occur, so one has size \(v\ge(n/2)(\alpha/4)^{k-1}\). Choose \(N\) large enough that the lower bound is at least two. In a single class the first doubled center determines the entire tuple. Two of these first centers in \([0,2N)\) have positive separation

\[
 d\le 2N/(v-1)\le 4N/v\le (8/\alpha)(4/\alpha)^{k-1}.
\]

Their empirical functions translate exactly by \(d\). Translation invariance of the norm and the two error bounds give \(\|F(\cdot+d)-F\|_2\le2\sqrt{2n/k}\).

Take \(k=\lceil8192 L^2/\alpha_0^2\rceil\). Write \(P=\{jd:-L\le j\le L\}\) and let \(\mu_P\) give each of its sites mass \(1/(2L+1)\). Iterating the single-step inequality for \(|j|\le L\) and averaging yields \(\|F*\mu_P-F\|_2\le\alpha\sqrt n/32\). In particular,

\[
 \sum_{b\in A}(F*\mu_P)(b)\le 1+\alpha n/32. \tag{1}
\]

The upper bound on \(d\) depends only on \(\alpha_0,L\), so we can also require \(R=Ld\le\alpha N/256\) and \(\alpha n\ge16\).

## Why the smoothed count forces a denser progression

Set \(g=1_A*\mu_P\), the fraction of occupied sites in each translate of \(P\). It has total mass \(n\) and support in \([-R,N-1+R]\). Suppose every translate has density at most \(\tau=\alpha(1+\alpha/64)\). Since \(g\) and \(\alpha1_I\) have equal mass, their absolute difference sums to twice the total positive excess. Hence

\[
 \|g-\alpha1_I\|_1\le 2N(\tau-\alpha)+4R\tau\le \alpha n/16. \tag{2}
\]

At least \(n^2/4\) ordered pairs \((c,b)\in A^2\) satisfy \(2c-b\in I\). Split at \(N/2\). In the lower half, take the larger of two points as \(c\); in the upper half, take the smaller. For half sizes \(n_1,n_2\) this gives at least \((n_1^2+n_2^2)/2\).

By symmetry of \(P\), \(\sum_{b\in A}(F*\mu_P)(b)=n^{-1}\sum_{b,c\in A}g(2c-b)\). Each fixed integer \(2c-b\) occurs at most \(n\) times. Replace \(g\) by \(\alpha1_I\) and use (2). This gives a lower bound \(\alpha n/4-\alpha n/16=3\alpha n/16\), exceeding (1). Therefore some translate has the stated density increment.

## Calibration for the unrestricted addition problem

**PROVED ON PAPER.** If \(\alpha_*=\limsup_N r_3(N)/N>0\), choose \(0<\alpha_0<\alpha_*\) so close that \(\alpha_0(1+\alpha_0/64)>\alpha_*\). For each fixed \(L\) apply the increment to an arbitrarily large set of density at least \(\alpha_0\). Pulling the occupied sites of the resulting progression back to \([0,2L+1)\) preserves progression-freeness. The resulting uniform lower bound on \(r_3(2L+1)/(2L+1)\) exceeds \(\alpha_*\) as \(L\to\infty\), a contradiction.

Now let \(X,Y,Z\) be arbitrary \(n\)-site integer caps. If at least \(\delta n^2\) pairs satisfy \(x+y\in Z\), Cauchy–Schwarz gives \(\sum_s r_{X+Y}(s)^2\ge\delta^2 n^3\). Recount equal sums as equal differences and apply Cauchy–Schwarz again. One of \(X,Y\) has additive energy at least \(\delta^2 n^3\). The quantitative Balog–Szemerédi–Gowers theorem gives a subset of that cap of size \(\gg_\delta n\) and bounded difference ratio depending only on \(\delta\). Our interval modeling argument places a positive fraction of this subset in an interval of size \(O_\delta(n)\), preserving the cap property and a positive density depending only on \(\delta\). The interval lengths go to infinity, contradicting the preceding paragraph. Thus \(T(n)=o(n^2)\). Alternatively, the short-graph localization for a positive-density integer curvature witness produces such a small-difference cap; an integer shear preserves its tested additions before applying the same model. [Energy and interval modeling](Rounded-midpoints-and-the-original-progression-count.md) · [Reiher and Schoen](https://arxiv.org/abs/2308.10245) · [Short-graph localization](Isolating-unit-second-differences-and-extracting-short-chords.md)

**IDEA.** This is a baseline for Claude's R0 test. The elementary sampling step supplies approximate periodicity for any such convolution. It makes no use of the recently found repeated four-anchor configurations. To demonstrate leverage specific to those configurations, one would need to replace that step or improve its scale. Here \(k\) grows quadratically with the desired length and our bound on the step grows exponentially in \(k\). This proof gives no improvement to the known quantitative upper bound.

**COMPUTED.** The exact tests cover the sampling identity, empirical translates, the reflected smoothing identity, and the lower bound on pairs reflecting inside the interval. They test finite identities used in the proof. [Verifier](../work/phase48_reflection_sampling.py) · [Transcript](../work/phase48_reflection_sampling.log)
