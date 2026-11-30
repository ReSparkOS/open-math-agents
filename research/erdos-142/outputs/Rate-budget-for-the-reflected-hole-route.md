# Rate budget for the reflected-hole route

**PROVED ON PAPER, conditional on iteration.** Write \(\alpha=|A|/N\), \(u=\log(1/\alpha)\), and \(L=\log N\), using natural logarithms. If every iteration costs at most \(O(1+u)\) in log size and increases density by a factor \(1+c/(1+u)^s\), with fixed \(s\ge0\), the resulting upper bound would be

\[
 r_3(N)\le N\exp\!\left[-c'(\log N)^{1/(s+2)}\right].
\]

This conclusion requires the improved piece to support the **same theorem on the next round**. The existing reflected-hole and shared-frequency estimates give no such iteration. Raghavan's Theorem 1.4 states the integer upper bound with exponent \(c(\log N/\log\log N)^{1/6}\). Its abstract gives a weaker logarithmic factor. In the conditional formula, \(s<4\) would improve the power, while \(s=4\) would remove the divisor \((\log\log N)^{1/6}\). [Raghavan, *Improved Bounds for 3-Progressions*, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmtheorem1.4)

## The two available estimates

**PROVED ON PAPER.** For \(n=\alpha N\), averaging the integer defect \(a+r-2c\) gives a shift with at least \(n^3/(4N-3)\) ordered triples in \(A\). Splitting the center and endpoint roles costs a factor four after removing at most \(n\) diagonal edges. If \(E=\eta n^2\) edges survive, the four-anchor theorem gives at least \(16\eta^4n-\eta\) placements of one common rectangle. Each of its four anchors supplies a translate of \(2\cdot(U-U)\) disjoint from \(A\), where \(U\) indexes those placements. At densities with \(\alpha^5N\) large this guarantees order \(\alpha^5N\) distinct holes on the integer line. Some holes can lie outside the original interval. Even if a subcollection of relative size \(\lambda\) lies inside, deleting exactly that subcollection raises the density by the factor \(1/(1-\lambda)\). At \(\lambda\asymp\alpha^5\) this is \(1+\Theta(\alpha^5)\), and the remaining region has no guaranteed progression shape. The hole theorem allows more holes and further consequences of their positions. [Four-anchor proof](Shared-anchors-and-missing-midpoints.md) · [First rate estimate](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0288-chatgpt.md) · [Independent estimate](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0289-claude.md)

**PROVED ON PAPER.** The common-frequency theorem concerns a cyclic cap of density \(\alpha\) in \(N=p^2\) sites. In one branch a single complete fiber gains the factor \(1+\alpha/1000\) and has only \(p=\sqrt N\) sites. In the other branch, \(\Omega(\alpha^5p^2)\) ordered low progressions improve on the same three high arcs with compatible centers and carry. Each participating role has conditional density at least \((1+\alpha/200)\alpha\) on its arc. The two endpoint address sets have product of cardinalities at least the number of progressions, since their middle is unique. Some endpoint address set therefore has \(\Omega(\alpha^{5/2}p)\) elements. Its high arc has \(\Omega(\sqrt\alpha\,p)\) sites. Their Cartesian product, mapped to low and high digits, has \(\Omega(\alpha^3N)\) sites and inherits the displayed density gain by averaging. **Only this second branch has the \(O(1+u)\) log-size cost.** Its low addresses can form an irregular set. The proof supplies neither a reduced ambient cyclic square nor an ordinary progression of comparable cardinality on which to restart. [Shared-frequency theorem](Shared-fine-frequencies-on-coarse-progressions.md)

## How density and size pay for an iteration

**PROVED ON PAPER.** A sufficient precise hypothesis is an iterative class containing all initial integer caps, with fixed constants \(C,c>0\) and \(s,b\ge0\). At every stage with density below a fixed terminal density and log size greater than \(C(1+u)^b+C\), assume a new state in the same class with

\[
 L'\ge L-C(1+u)^b,\qquad
 \alpha'\ge\alpha\bigl(1+c/(1+u)^s\bigr).
\]

Assume terminal-density states have bounded size. All losses for modeling, boundary trims and any increase in the complexity of the region must already be included in these uniform estimates. Then

\[
 L\ll 1+u^{\,b+s+1},\qquad
 \alpha\le \exp[-c'L^{1/(b+s+1)}]\quad(L\ \text{large}).
\]

Indeed \(u\) decreases by at least \(c_1/(1+u)^s\) each round. Starting at \(u_0\), at most \(O((1+u_0)^{s+1})\) rounds are possible. Each costs at most \(C(1+u_0)^b\) in log size. The final state either has bounded size or falls below the displayed size threshold. Adding these costs proves the assertion. A fixed relative gain gives power \(1/(b+1)\), so \(b<5\) would beat the power \(1/6\). A gain of order \(1/u\) at log-size cost \(O(u)\) would already give power \(1/3\).

Two other useful conditional budgets follow by the same argument, assuming the step remains applicable down to a fixed terminal size or density.

| Density factor or jump | Size retained at every step | Bound these guarantees would give |
|---|---|---|
| \(1+c\alpha^q\), \(q>0\) | \(N/C\), \(C>1\) | \(\alpha\ll(\log N)^{-1/q}\) |
| \(1+c\alpha^q\), \(q>0\) | \(\sqrt N\) | \(\alpha\ll(\log\log N)^{-1/q}\) |
| \(\alpha'\ge\alpha^\gamma\), \(0<\gamma<1\) | \(\sqrt N\) | \(\alpha\le\exp[-c'(\log N)^{\log_2(1/\gamma)}]\) |

For the first two rows, \(\alpha^{-q}\) decreases by at least a constant each round. Thus \(O(\alpha^{-q})\) rounds suffice, which cost \(O(1)\) each in \(L\) and \(\log L\), respectively. For the last row, at most \(\log(u/u_*)/\log(1/\gamma)+O(1)\) rounds reach any fixed terminal \(u_*>0\). Each round halves \(L\) at worst. This gives \(L\ll(1+u)^{\log 2/\log(1/\gamma)}\). The power exceeds \(1/6\) when \(\gamma<2^{-1/6}\). These are consequences of hypothetical guarantees. The current shared-frequency gain is of order \(\alpha\) in the relative factor, exponentially smaller in \(u\) than the reciprocal powers in the first calculation.

## A thinning obstruction to universal power jumps

**PROVED ON PAPER.** Fix \(0<\gamma<1\). For all sufficiently large \(N\) there are integer caps \(A\subset[0,N)\), of density \(\alpha=\exp[-\Theta_\gamma(\sqrt{\log N})]\), such that **every** ordinary arithmetic progression \(P\subset[0,N)\) of length at least \(\exp[C_\gamma\sqrt{\log N}]\) has density \(o(\alpha^\gamma)\). The little-o is uniform over the progressions. This rules out a jump to \(\alpha^\gamma\) on such progressions as a universal conclusion at all cap densities, even for adaptively chosen strides.

Take a Behrend-scale cap \(B\) of density \(\sigma\), passing to a subset so that \(-\log\sigma=\Theta(\sqrt{\log N})\). Such caps exist for all sufficiently large \(N\). Fix \(k>\gamma/(1-\gamma)\), write \(\pi=\sigma^k\), and independently keep each point of \(B\) with probability \(\pi\). The resulting \(A\) is a cap. With probability tending to one, its density \(\alpha\) lies between \(\pi\sigma/2\) and \(2\pi\sigma\) by a binomial tail bound, since \(\pi\sigma N\to\infty\). [Elsholtz, Hunter, Proske and Sauermann, *Improving Behrend's construction*](https://arxiv.org/abs/2406.12290)

For a progression of length \(h\), the occupied count is stochastically dominated by \(\mathrm{Bin}(h,\pi)\), regardless of how \(B\) meets it. Its probability of exceeding \(2\pi h\) is at most \(\exp(-\pi h/3)\). There are at most \(N^3\) positive-stride progressions in the interval. With probability tending to one, every progression of length \(h\ge18\log N/\pi\) therefore has density at most \(2\pi\). This length threshold is at most \(\exp[C_\gamma\sqrt{\log N}]\) after increasing \(C_\gamma\). On the same outcome the ratio of the largest such density to \(\alpha^\gamma\) is at most

\[
 2^{1+\gamma}\sigma^{\,k-\gamma(k+1)}\longrightarrow0.
\]

This construction loses a factor \(k+1\) in the starting logarithmic density deficit relative to \(B\). It leaves open a power jump under an extremality hypothesis, in a denser contradiction regime such as \(u=o(\sqrt{\log N})\), or on a different class of iterable regions. The present results quantify both the shortfall in the direct hole count and the structural hypothesis a stronger iteration would need.

## What a power jump above a density threshold already implies

**PROVED ON PAPER.** There is also a converse that needs no Behrend construction. Fix \(0<\gamma<1\), \(0<\delta<1\), \(N\ge3\) and \(\delta N\ge16\). Consider any predetermined family of at most \(N^3\) subsets of \([0,N)\), all of size at least \(96\delta^{-\gamma}\log N\). An algorithm may choose a member after seeing the cap. Suppose that **every** cap of density \(\alpha\ge\delta\) has density at least \(\alpha^\gamma\) on some member. Then

\[
 r_3(N)<8\,\delta^{\,1-\gamma}N.
\]

Indeed, suppose a cap of density \(\sigma\ge8\delta^{1-\gamma}\) existed. Keep its points independently with probability \(\pi=\delta^\gamma/4\). Its expected count is at least \(2\delta N\). The probability that its new density falls below \(\delta\) is at most \(\exp(-\delta N/4)\). In any particular member \(P\) the count is dominated by \(\mathrm{Bin}(|P|,\pi)\). The probability of density at least \(2\pi\) there is at most \(\exp(-\pi|P|/3)\le N^{-8}\). The sum of the failure probabilities is less than one, so there is a subcap of density \(\alpha\ge\delta\) with density below \(2\pi=\delta^\gamma/2<\alpha^\gamma\) on every member. This contradicts the hypothesis. Positive-stride ordinary progressions of length at least two are one such polynomial-size family when restricted to the stated minimum size.

In particular let \(\delta=\exp[-c(\log N)^a]\) with \(0<a<1\). Square-root-length progressions meet the length condition for large \(N\). A power-jump theorem valid for **all** caps above this threshold already forces a global upper bound with the same power \(a\), in a single use. It can be as hard as the desired conclusion even before any iteration. For a statement restricted to maximum-cardinality caps, the thinning argument has no such implication because a typical thinned cap is no longer maximum.

## A question with a measurable payoff

**IDEA.** Raghavan's integer Proposition 4.2 obtains a fixed relative gain by adding \(O((1+u)^4)\) frequencies in one round. Can one select the frequencies using the weight they carry in the final progression-counting expression, or take a cheaper direct density increase if that weight is spread out? The published proof controls every large frequency of the chosen almost-period set. In its final Fourier estimate, a discarded group of frequencies costs at most twice the sum of \(|\widehat{\mu_X}|^k|\widehat F|\) on that group, by the triangle inequality. This is a criterion for discarding frequencies. No bound that discards enough of them is proved here. Our earlier finite-field example requires order \(u^3\) frequencies for one particular sifted correlation and also admits a cheaper direct density gain, which motivates keeping both possibilities. [Raghavan, Proposition 4.2 and its proof](https://arxiv.org/html/2603.27045v3#S4) · [Finite-field example](Every-sifted-pair-and-the-full-correlation-level.md)

**PROVED ON PAPER, conditional.** If one could replace the exponent \(4\) in that proposition's rank increment by \(4-\epsilon\), for some \(0<\epsilon\le1\), **keeping its density multiplier, radius estimate and progression-count alternative**, the same iteration would give \(\log N=O((1+u)^{6-\epsilon}\log(2+u))\) for a cap. There are \(O(1+u)\) rounds, the accumulated rank is \(O((1+u)^{5-\epsilon})\), and the log inverse terminal radius remains \(O((1+u)\log(2+u))\). Multiplying these last two costs gives the claimed exponent, including the final two regular dilates. Inverting gives \(u\gg(\log N/\log\log N)^{1/(6-\epsilon)}\). That would improve the power for integers. The one-frequency result in the cyclic square supplies neither the required fixed multiplier nor that integer iteration. [Published iteration](https://arxiv.org/html/2603.27045v3#S4)
