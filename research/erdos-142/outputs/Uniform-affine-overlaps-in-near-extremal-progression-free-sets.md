# Near-extremal progression-free sets with bounded overlap under every affine dilation

**PROVED ON PAPER.** Write \(u=\log(N/r_3(N))\). There is an absolute \(K\) such that for every sufficiently large \(N\) one can choose a prime \(2N<P<4N\) and a progression-free \(C\subset\mathbb F_P\) of density \(\alpha\) satisfying
\[
 u\le\log(1/\alpha)\le u+O(\sqrt u),\qquad
 |C\cap(kC+t)|\le K\alpha^2P
 \quad\text{for all } k\in\mathbb F_P\setminus\{0,1\},\ t\in\mathbb F_P.       \tag{1}
\]
The same \(C\) can satisfy \(\|R_C\|_p\le e^{Kp}\) for every real \(p\ge1\), where \(R_C(t)=|C\cap(C-t)|/(P\alpha^2)\). For any prescribed fixed \(\delta>0\), the energy can also be at most \((1+\delta)|C|^4/P\) with the constants then allowed to depend on \(\delta\). This strengthens the all-moment construction on its stated scales. [Construction and parameters](Controlling-all-fixed-difference-moments-in-near-extremal-caps.md)

For example, every sum has at most \(K\alpha^2P\) ordered representations as \(x+y\) with \(x,y\in C\). At \(2c\) for \(c\in C\), there is exactly one such representation. The location of these exceptional sums still identifies a progression-free set even after (1) has been imposed. Proving a leading-order upper bound for every sequence with (1) would give that upper bound for the original integer problem.

Shmerkin's Lemma 2.3 gives a full-cell construction confining each circle progression to one cell. Shmerkin and Suomala study convolution densities and intersections of random measures under linear transformations in Euclidean space. The density transfer in (1) concerns every finite prime-cycle slope through every sufficiently large integer extremal scale. [Shmerkin, Lemma 2.3](https://arxiv.org/pdf/1510.07596#page=8) · [Shmerkin and Suomala, §13](https://arxiv.org/pdf/1409.6707#page=84)

## A bound on continuous cell overlaps

**PROVED ON PAPER.** Let \(U\subset\mathbb F_M\) be the \(h\) occupied tags at the parent prime. Define \(K_M\) as the maximum of \(M|U\cap(kU+t)|/h^2\) over invertible nontranslation affine maps. For a uniform \(i\in U\) and an independent real \(V\) uniform on \([0,1)\), set \(X=(i+V)/M\) in the circle, and let \(Y\) be independent with the same law. Each has density \(W=(M/h)1_{\cup_{i\in U}[i/M,(i+1)/M)}\).

For coprime nonzero integers \(a,b\) with \(a+b\ne0\), the circle density of \(aX+bY\) is bounded everywhere by \(\max(2,K_M)\). If \(|a|\ge M/2\), conditioning on the first tag gives a wrapped uniform interval of length \(L=|a|/M\). Its density is at most \(\lceil L\rceil/L\le2\) almost everywhere. Averaging over the tag and adding the independent \(bY\) preserves the bound. The same holds for \(|b|\ge M/2\). These sums have a continuous density since both summands have bounded densities and translations are continuous in \(L^1\).

In the remaining case \(0<|a|,|b|<M/2\), all three of \(a,b,a+b\) are nonzero modulo \(M\). The residue \(r=ai+bj\bmod M\) of two independent uniform tags has each atom at most \(K_M/M\), by the definition of \(K_M\) applied to the slope \(-b/a\). Thus the density of \(aX+bY\) is dominated by \(K_M\) times the law obtained by replacing \(r\) by an independent uniform residue. That law is Haar on the circle. Indeed \(aV+bV'\bmod 1\) is uniform for independent uniform \(V,V'\), and an independent uniform residue randomizes the integer part modulo \(M\). This proves the bound.

## All slopes on the prime grid

**PROVED ON PAPER.** An ordered overlap on \(\mathbb F_Q\) is the number of pairs \(x,y\in C\) solving \(x-ky=t\). For every \(k\notin\{0,1\}\), it has an equivalent form \(ax+by=c\bmod Q\), where \(a,b\) are coprime nonzero integers, \(a+b\ne0\bmod Q\), and \(\max(|a|,|b|)\le2\sqrt Q+2\). To see this, sort the residues \(jk\bmod Q\), \(0\le j\le\lceil\sqrt Q\rceil\), in intervals of length \(\lceil\sqrt Q\rceil\). Two lie in one interval. Their difference gives \(b=-ak\bmod Q\) with the required short representatives. Dividing both coefficients and the modular right hand side by their integer gcd preserves the equation.

Take a grid solution \((x_0,y_0)\). The entire grid fibre is \((x_0+bz,y_0-az)\), \(z\in\mathbb F_Q\). In circle coordinates the same line, parameterized over one full period, is the complete Haar fibre of the map \((x,y)\mapsto ax+by\) because \(\gcd(a,b)=1\). Thus the continuous average of the two full-cell indicators on this line, multiplied by \((M/h)^2\), is exactly the circle density just bounded. The fibre average gives its continuous representative: under small translations in either intercept coordinate, the integral changes continuously by the \(L^1\) translation estimate and boundedness of the other factor.

Each full-cell indicator has total variation at most \(2h\). Their product restricted to this line has variation at most \(2h(|a|+|b|)\). The normalized average on the \(Q\)-grid therefore exceeds its circle value by at most \(O(M^2/(h\sqrt Q))\), uniformly in both slope and intercept. Trimming the full cells only decreases the counts.

## The induction

**PROVED ON PAPER.** Use the independent affine cap in each occupied cell, the deterministic normalization \(a_0=sh/M\), and \(\eta=1/\log M\) from the linked construction. In the expectation of the normalized grid overlap, pairs from different cells have retention probability \(s^2\). Pairs of distinct sites in the same cell have probability at most \((1+O(\eta))s^2\). Each nontranslation map fixes exactly one point, which adds at most \(1/(Qa_0^2)\). Resampling any one cell changes at most \(2|I_j|\) pair summands. Consequently the same bounded-differences estimate used for translations gives error at most \(\eta\) simultaneously for the fewer than \(Q^2\) new tests as well. Condition (4) of the all-moment proof dominates \(2\log Q\), and hence gives one common realization for the size, translations and all these affine maps.

Both \(M^2/(h\sqrt Q)\) and \(1/(Qa_0^2)\) are \(o(\eta)\). For the inner stages, \(\log M=(\log Q)^{3/4}+O(1)\), \(h/M\ge e^{-O(\sqrt{\log M})}\) and \(a_0\ge e^{-O(\sqrt{\log Q})}\). At the final stage \(\log M=10t+O(1)\) with \(t=u+O(1)=O(\sqrt{\log Q})\) and the same inequalities hold. Dividing by the square of the observed size normalization, which is \(1+O(\eta)\), yields
\[
 K_Q\le(1+O(\eta))\max(2,K_M)+O(\eta).
\]
Along each chain the sum of the \(\eta\)'s is bounded absolutely, and the starting constants are bounded by the fixed cutoff. This proves an absolute bound through every stage, including the final one. Changing the cutoff for the optional fixed energy tolerance changes that absolute constant to \(K_\delta\). The size and progression-free properties are those of the original construction.

## A weighted consequence

**PROVED ON PAPER.** Let \(\nu=1_C/\alpha\), write \(\widehat F(\xi)=\mathbb E_x F(x)e^{-2\pi i\xi x/P}\), and take arbitrary complex \(f,g\) on \(C\). For any nonzero \(a,b\in\mathbb F_P\) with \(a+b\ne0\),
\[
 \sum_{\xi}|\widehat{f\nu}(a\xi)|^2|\widehat{g\nu}(b\xi)|^2
 \ \le\ K\,\mathbb E_{x\in C}|f(x)|^2\,\mathbb E_{x\in C}|g(x)|^2.             \tag{2}
\]
Indeed the left side is the mean square of the normalized weighted representation count of \(ax+by\). Apply Cauchy–Schwarz on each such fibre. Its unweighted normalized size is bounded by \(K\) in (1), and summing the remaining squared weights counts each ordered pair once. In particular \(a=b=1,\ f=g\) gives a weighted fourth-power Fourier estimate for all functions on the same near-extremal cap. The argument gives exponent four. Obtaining a bound strong enough to force a progression requires further work.

Green and Tao's transference argument uses a Fourier estimate at an exponent strictly between two and three, together with Fourier uniformity. The fourth-power estimate alone leaves that step open. [Green and Tao, Proposition 5.1](https://www.numdam.org/article/JTNB_2006__18_1_147_0.pdf#page=16)
