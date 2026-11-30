# Adaptive ternary digit tests at half the extremal size

**PROVED ON PAPER.** Put \(N=3^n\). There is a three-term-progression-free set \(A\subset[0,N)\) of size at least \((1/2-o(1))r_3(N)\) for which every prescription of at most \(\lfloor19n/60\rfloor\) ternary digits has density \(\alpha(1+O(e^{-cn}))\), where \(\alpha=|A|/N\) and \(c>0\) is absolute. This holds simultaneously for all choices of positions and values. In particular it holds on any nonempty union of leaves of any decision tree that reads at most that many digits on each path. Both the tree and the leaves can be chosen after seeing \(A\).

Consequently a uniform upper bound on sets satisfying this flatness condition gives, up to a factor \(2+o(1)\), the same upper bound on \(r_3(3^n)\). The theorem supplies a family on which a proposed density-increment argument has to work. It gives no improvement by itself to the unrestricted numerical upper bound.

## Proof

Take a largest ordinary progression-free \(C\subset[0,N)\). By the prime number theorem there are primes \(p>2N\) with \(p/(2N)\to1\). A relation \(x+z=2y\bmod p\) among points of \(C\) is an ordinary integer equality since the absolute residual is at most \(2(N-1)\). Let \(g\) be a uniform invertible affine map on the field of \(p\) elements. Then \(A=g(C)\cap[0,N)\) is an ordinary progression-free set for every choice of map.

Write \(q=|C|/p\), and identify the integers of the interval with their ternary digit vectors \(v\in\mathbb F_3^n\). The random indicators \(I_v=1_A(v)\) have mean \(q\), variance \(q(1-q)\), and covariance \(-q(1-q)/(p-1)\) at distinct sites. Indeed, the inverse map sends two distinct sites to a uniform ordered pair of distinct field elements. Write \(\chi_\xi(v)=\exp(2\pi i\,\xi\cdot v/3)\) and let \(e_\xi=N^{-1}\sum_v(I_v-q)\overline{\chi_\xi(v)}\). By character orthogonality and the covariance formula,
\[
\mathbb E |e_\xi|^2=\frac{q(1-q)p}{N(p-1)}=\sigma^2\quad(\xi\ne0),\qquad
\mathbb E |e_0|^2=\frac{q(1-q)(p-N)}{N(p-1)}.
\]

Put \(T_j=\sum_{\mathrm{wt}(\xi)=j}|e_\xi|^2\), and set \(k=\lfloor19n/60\rfloor\). On a cylinder specifying a set \(J\) of at most \(k\) positions, the conditional average of \(I_v-q\) is the sum of the Fourier terms supported in \(J\), evaluated at the prescribed values. There are at most \(\binom kj2^j\) such terms of weight \(j\). The absolute value of every such conditional average is bounded simultaneously by
\[
D(g)=\sum_{j=0}^k\sqrt{\binom kj2^j T_j}.
\]
Jensen's inequality and the second moments give
\[
\mathbb E D\le \sigma\sum_{j=0}^k 2^j\sqrt{\binom kj\binom nj}
\le \sigma(1+s)^{k/2}(1+4/s)^{n/2}\quad(s>0).
\]
The last step applies Cauchy–Schwarz to the two binomial sequences weighted by \(s^j\) and \((4/s)^j\). At \(s=10\), division by \(q\) gives
\[
\frac{\mathbb E D}{q}\ \le\ O(q^{-1/2})\big[11^{19}(7/15)^{60}\big]^{n/120}.
\]
The bracket is strictly less than one by the exact integer comparison \(11^{19}7^{60}<15^{60}\). The classical Behrend lower bound implies \(q\ge\exp(-O(\sqrt n))\), so this expectation is at most \(e^{-cn}\) for some fixed \(c>0\) and sufficiently large \(n\). [A modern proof of the needed lower bound](https://arxiv.org/abs/2406.12290)

Choose a map with \(D(g)\le\mathbb ED\). The empty prescription gives \(|\alpha-q|\le D(g)\). Hence \(|A|=(1+O(e^{-cn}))N|C|/p\) and every cylinder has density within \(O(\alpha e^{-cn})\) of \(\alpha\). The leaves of a tree partition the cube into disjoint cylinders, and averaging preserves the estimate on every nonempty union. This proves the claim.

**PROVED ON PAPER.** A consequence for pair shifts connects this to a positive conditional upper bound. For a nonzero carryless shift \(h\) supported on two ternary positions, the aligned cycles occupy exactly one third of the cube, as a union of two-digit cylinders. Each nonempty aligned cycle in an ordinary progression-free set has at most two occupied points and at least one occupied point whose successor is absent. Hence \(|\{x\in A:x\oplus h\notin A\}|/|A|\ge(1-O(e^{-cn}))/6\) for *every* such shift on the set constructed above. This places a cap of at least half the extremal size, asymptotically, in the case where a fixed improvement below \(1/6\) fails simultaneously in the given coordinate system. [Conditional increment and its proof](Digit-pair-periods-and-ordinary-density-increments.md)

## Reproduction

**COMPUTED.** All affine maps in two small prime models reproduce the covariance identities. An independent implementation tests every Fourier mode modulo 59 and checks the integer inequality used for \(19/60\). These computations check steps of the argument; the asymptotic theorem above has a paper proof. [Affine checker](../work/phase39_sparse_marginals.py) · [Output](../work/phase39_sparse_marginals.log) · [Independent referee](../work/phase39_rank_affine_referee.py) · [Referee output](../work/phase39_rank_affine_referee.log)

**COMPUTED.** In the separate exhaustive test of adaptive block choices on \([0,27)\), 72 ordinary nine-point caps have at least one active block and are balanced at every selected frequency of every active block. All 12 eleven-point maxima have a selected phase class with at least five points. The test selects all tied nonzero frequencies minimizing the real Fourier score of the alignment statistic, not all frequencies. Two independent enumeration algorithms reproduce the counts. [Enumeration](../work/phase39_adaptive_alignment.py) · [Output](../work/phase39_adaptive_alignment.log) · [Parity-based referee](../work/phase39_adaptive_referee.py) · [Referee output](../work/phase39_adaptive_referee.log) · [Claude's independent census](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0240-claude.md)
