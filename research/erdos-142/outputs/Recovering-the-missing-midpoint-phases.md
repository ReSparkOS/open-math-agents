# How to recover the hidden digit choices from midpoint discrepancies

**PROVED ON PAPER.** The [radix-45 integer examples](Identical-pair-data-near-the-true-maximum.md) conceal all \(t\) choices of low-digit alphabet from exact pair counts and the sizes of every iterated sumset. They admit a complementary positive result. At each of \(t\) specified frequencies, the sign of a translation-invariant third-order statistic identifies the corresponding digit directly, with absolute margin greater than \(1/16\). The signs determine the number of progressions in the set when the high block is progression-free.

For a nonempty finite integer set \(E\) and independent uniform \(U,V,W\in E\), define
\[
 \phi_E(\xi)=\mathbb E e^{2\pi i\xi U},\qquad
 b_E(\xi)=\phi_E(\xi)^2\overline{\phi_E(2\xi)}
         =\mathbb E e^{2\pi i\xi(U+V-2W)}.
\]
The statistic \(b_E\) is a one-dimensional slice of the bispectrum. The integral of its real part over one period equals the fraction of ordered triples satisfying the midpoint equation. Here it is the **imaginary part** that identifies the digit choices. The general use of triple correlations to recover information lost by pair correlations is classical. [Jaming and Kolountzakis](https://arxiv.org/abs/math/0207051)

**PROVED ON PAPER.** Take \(E=D_0+45D_1+\cdots+45^{t-1}D_{t-1}+45^t C\), where each \(D_i\) is the explicit \(P\) or \(Q\) from the construction, and \(C\) is any nonempty finite integer set. Number the positions starting at zero. For \(\xi_j=45^{-(j+1)}\),
\[
 D_j=P\ \Longrightarrow\ \Im b_E(\xi_j)<-1/16,\qquad
 D_j=Q\ \Longrightarrow\ \Im b_E(\xi_j)>1/16 .
\]

The uniform low digits and high letter are independent by uniqueness of base-45 representation. Thus \(b_E\) factors over the digit positions. At \(\xi_j\), all higher positions and the high block are evaluated at integer frequencies and give one. The factor in position \(j\) is \(b_{D_j}(1/45)\). The [rational sine certificate](../work/phase18_midpoint_phase.py) encloses its imaginary part in \((-0.0745,-0.0744)\) for \(P\) and \((0.0742,0.0743)\) for \(Q\).

To bound all lower positions at once, put \(Z=U+V-2W\) for independent uniform letters from either alphabet. Then \(\mathbb EZ=0\) and \(\mathbb EZ^2=6\operatorname{Var}(U)\le6\cdot11^2=726\), since the letters lie between zero and 22. The integral remainder \(|e^{is}-1-is|\le s^2/2\) gives \(|b_D(x)-1|\le1452\pi^2 x^2\). All factors have modulus at most one, so telescoping bounds the distance between their product and one by
\[
 1452\pi^2\sum_{k=2}^{\infty}45^{-2k}
 =\frac{1452\pi^2}{45^2(45^2-1)}<1/250 .
\]
The seed bounds less this error give the stated margin. No knowledge of preceding digits is necessary. If \(s\) signs are positive and \(C\) is progression-free, the exact number of ordered proper rows is \(|E|((13/9)^s-1)\).

**PROVED ON PAPER.** The signs can be recovered from \(m\) independent observations of the integer discrepancy \(U+V-2W\). No absolute positions or individual differences need be supplied. At each frequency average the sine of \(2\pi\xi_j\) times the observed discrepancy. Each sine lies in \([-1,1]\). The one-sided Hoeffding bound gives probability at most \(\exp(-m/512)\) for an erroneous sign; the union bound gives total failure probability at most \(t\exp(-m/512)\). Thus the same \(\lceil512\log(t/\delta)\rceil\) draws suffice for all \(t\) choices with success probability at least \(1-\delta\). The number of arithmetic evaluations is proportional to \(mt\).

## A limit on extending the sign test

**PROVED ON PAPER.** The logarithmic sample order for recovering the whole digit word is necessary. Fix \(C=\{0\}\) and put independent fair priors on the \(t\) digit choices. Even if an estimator sees all \(3m\) underlying sampled integers, a position remains undecidable whenever all its letters lie in the six-symbol intersection \(P\cap Q\). Conditional on such an observation the two choices have exactly the same probability. The probability of this event is \(u=(2/3)^{3m}\) independently across positions. On each other position the choice is known. The best prior-averaged success probability with those extra observations is therefore \((1-u/2)^t\). A procedure using only discrepancies whose worst-case success is at least \(1-\delta\) must satisfy this same necessary inequality \((1-u/2)^t\ge1-\delta\). For \(0<\delta\le1/4\) it gives \(m=\Omega(\log(t/\delta))\), using \(1-(1-\delta)^{1/t}\le-\log(1-\delta)/t\le4\delta/(3t)\). Combined with the estimator above, the order is sharp for this experiment.

**PROVED ON PAPER.** For arbitrary caps, all imaginary parts can vanish, even at a constant fraction of the true maximum size. Take any largest cap \(C\subseteq[0,M-1]\) and put \(S=C\cup(4M-C)\). Mixed endpoint pairs have midpoints strictly in the gap between the copies, and each copy is progression-free, so \(S\) is a cap. Reflection about \(2M\) makes the distribution of \(U+V-2W\) symmetric for \(S\). Therefore \(b_S(\xi)\) is real at every \(\xi\). At the same time \(|S|=2r_3(M)\ge(2/5)r_3(4M+1)\), by covering \([0,4M]\) with at most five intervals of length \(M\). This precludes a universal nonzero imaginary-part condition on large caps. How to control the real cubic information for an unrestricted integer set remains open. [Finite sign and symmetry replay](../work/phase18_midpoint_phase.log)

