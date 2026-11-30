# Fourier restriction can fail on near-extremal affine-uniform caps

**PROVED ON PAPER.** Let \(u=\log(N/r_3(N))\). For every sufficiently large \(N\) there are a prime \(2N<P<4N\) and a progression-free set \(A\subset\mathbb F_P\) of density \(\alpha\), with
\[
 u\le\log(1/\alpha)\le u+O(\sqrt u),\qquad
 |A\cap(kA+t)|\le K\alpha^2P\quad(k\ne 0,1,\ t\in\mathbb F_P),
\]
but
\[
              \|\widehat{\nu_A}\|_3\ge \exp(c\sqrt u),
              \qquad \nu_A=1_A/\alpha ,
\]
for absolute \(c>0,K<\infty\). In fact the same cap satisfies
\[
 \sum_{\xi\ne0}|\widehat{\nu_A}(\xi)|^2|\widehat{\nu_A}(2\xi)|
 \ge\exp(c\sqrt u),\qquad
 \sum_{\xi\ne0}\widehat{\nu_A}(\xi)^2\widehat{\nu_A}(-2\xi)
 =-1+\frac1{P\alpha^2}.
 \tag{*}
\]
The Fourier transform uses normalized Haar measure and its frequency norms use counting measure. The normalized indicator itself has unbounded Fourier norm at every exponent \(2<q<3\). This obstructs deducing the restriction hypothesis of Green–Tao Proposition 5.1 from the displayed affine condition, even at nearly optimal integer logarithmic density. Equation (*) locates the loss in taking absolute values in the actual progression sum. [Green–Tao, Proposition 5.1](https://www.numdam.org/article/JTNB_2006__18_1_147_0.pdf#page=16)

The argument works at any prescribed \(2<q<4\), with constants depending on \(q\). For any fixed \(\delta>0\), the same examples can additionally have \(P E(A)/|A|^4\le1+\delta\), allowing \(K=K_\delta\). We explain at the end why the particular examples built here have large higher translation moments.

## Thin the coarsest tag set

Throughout let \(a=3/5\) for the result at exponent three. On every sufficiently large prime \(m\) the earlier recursive construction gives robust tags \(V\) of density \(\rho\ge e^{-O(\sqrt{\log m})}\), with all nontranslation affine overlaps at most \(K_0\rho^2m\). Robust means that a tag residual in \(\{-1,0,1\}\) forces all three tags equal. The construction gives sets at every prime in its inner induction. [Recursive tags](Controlling-all-fixed-difference-moments-in-near-extremal-caps.md) · [Affine bound](Uniform-affine-overlaps-in-near-extremal-progression-free-sets.md)

Independently retain each point of \(V\) with probability \(\lambda=m^{a-1}/\rho\). With probability tending to one the number retained is \(h=(1+o(1))m^a\) and every nontranslation affine map has at most \(K_1h^2/m\) pairs in the retained set \(U\), with \(K_1\) absolute. For the latter assertion, each map is a permutation with at most one fixed point. Its directed edges between distinct members of \(V\) break into paths and cycles. After suppressing opposite edges of two-cycles, color edges with at most three matchings. Within each matching the occupied-pair indicators are independent, each with mean \(\lambda^2\). The total mean in any matching is at most \(K_0m^{2a-1}\). The Chernoff bound at a sufficiently large constant multiple of this upper bound, the factor two for two-cycles, and a union bound over fewer than \(m^2\) maps prove the claim since \(2a-1>0\). The thinned tags are still robust.

For the optional energy statement start with \(V\) satisfying \(mE(V)/|V|^4\le1+\varepsilon\), for a sufficiently small fixed \(\varepsilon>0\), by the terminal-cutoff variant of the linked construction. With deterministic normalization \(Z=1_U/(\lambda\rho)\), the four-distinct energy terms retain the factor \(\lambda^4\). Repetitions contribute at most \(O(m^{1-2a})\) to \(\mathbb E\sum|\widehat Z|^4\), since \(U\) is a cap and \(\mathbb E|U|^2\ll m^{2a}\). Subtracting the zero-frequency fourth moment, which is at least one by Jensen, bounds the expected nonzero-frequency sum by \(\varepsilon+o(1)\). Markov gives a common realization of energy excess at most \(O(\varepsilon)\), the size estimate and all affine bounds.

## Concentration at a nontranslation slope

The two lifts use the construction from the preceding notes. At ambient prime \(Q\), tags on the smaller prime \(m\) determine cells \(I_i\) of grid size at most \(2Q/m\), trimmed by two grid steps at either end. In each occupied cell use an independent restricted affine copy of a short cap of density \(s\). The restricted multipliers preserve robustness and cost at most a fixed factor in two-point probabilities. The deterministic normalization for the resulting density is \(b=hs/m\).

For completeness, the improved concentration estimate only uses the available pairs at the slope being tested. Fix a nontranslation affine permutation \(g\) and put \(S=\bigcup I_i\). The grid incidence estimate from the affine note gives
\[
 |S\cap g^{-1}S|/Q \le (h/m)^2[K_*+O(m^2/(h\sqrt Q))],
 \qquad K_*=\max(2,K_1).
\]
It compares the grid line to its continuous circle fibre using coprime coefficients of size \(O(\sqrt Q)\). At both scales below the error term is \(o(1)\). [Full-cell line comparison](Uniform-affine-overlaps-in-near-extremal-progression-free-sets.md)

For each tag \(i\) let \(d_i\) count ordered pairs \((x,gx)\) in \(S^2\) incident to that cell, counting a pair at most once for that cell. Then \(\max_i d_i\le 4Q/m\) and \(\sum_i d_i\le2|S\cap g^{-1}S|\). Resampling tag \(i\) changes the normalized occupied-pair count by at most \(d_i/(Qb^2)\). Therefore
\[
  \sum_i \left(\frac{d_i}{Qb^2}\right)^2
                  \ll K_*\,\frac{m}{h^2s^4}.                     \tag{1}
\]
At distinct sites the joint retention probability is at most \(2s^2\), including when both belong to the same cell. A single fixed point contributes at most \(1/(Qb^2)\) to the expectation. Thus the normalized mean is bounded absolutely in terms of \(K_*\), and McDiarmid at tolerance one fails with probability at most \(2\exp(-c h^2s^4/(K_*m))\). If \(h^2s^4/m\gg K_*\log Q\), all \(Q(Q-2)\) tests hold simultaneously with probability tending to one. The observed density is \((1+o(1))b\) with probability tending to one in both lifts, by the zero-mode variance bound \(O(m/(hQs))\). A constant-factor change in the affine bound at each of these two stages is harmless.

## Two scales and a Fourier lower bound

Embed an integer extremizer in \(2N<P<4N\), with deficit \(t=u+O(1)=O(\sqrt{\log P})\). Choose primes \(M\asymp e^{10t}\) and \(m\asymp e^{B\sqrt t}\) by Bertrand, fixing \(B\) sufficiently large below. Lift the thinned \(h\asymp m^a\) tags to \(M\) using a short Behrend-scale seed with \(s_1\ge e^{-C\sqrt t}\), and lift its output to \(P\) using a short copy of the prescribed extremizer, \(s_2\asymp e^{-t}\). All cap and robustness conclusions are deterministic. [Physical rows and size estimates](Progression-free-sets-with-asymptotically-minimal-energy.md)

At the first step \(h^2s_1^4/m\gg \exp(((2a-1)B-4C)\sqrt t)\), which dominates \(\log M\) for sufficiently large \(B\). Its observed tag density is \(\rho_1\asymp s_1m^{a-1}\ge e^{-O(\sqrt t)}\). At the second step the corresponding quantity is \(M\rho_1^2s_2^4\ge\exp(6t-O(\sqrt t))\), which dominates \(\log P\) because the known Roth bound gives \(t/\log\log P\to\infty\). Both grid errors and both fixed-point errors tend to zero. We therefore obtain the stated all-slope bound and \(\alpha\asymp\rho_1s_2\). Averaging translates of a length-\(N\) interval gives the lower deficit \(u\). [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmtheorem1.4)

If requesting fixed energy excess, the nonzero Fourier error in each lift tends to zero in \(\ell^4\), in probability, by estimate (8) of the two-lift proof. Its first term at the first lift is \(m/(h^3s_1)\ll \exp((C-(3a-1)B)\sqrt t)\); at the second it is \(1/(M^2\rho_1^3s_2)=o(1)\). All terms with ambient denominators vanish. The grid mask does not increase the tag excess apart from a vanishing error. The \(o(1)\) Fourier errors in the \(\ell^4\) triangle inequality and the \(1+o(1)\) size normalizations therefore preserve the \(O(\varepsilon)\) bound on excess. The probability tending to one for these statements allows us to impose the affine bounds simultaneously. Choose \(\varepsilon\) sufficiently small in terms of \(\delta\).

Finally \(A/P\) is contained in \(h\) circle arcs of length at most \(1/m+1/M\), by inheritance from the root cells. For two independent uniform samples \(X,Y\in A\), at least \(1/h\) of pairs belong to the same assigned arc. Put \(n=\lfloor m/16\rfloor\). The Fejér kernel \(F_n(z)=n^{-1}|\sum_{j=0}^{n-1} e^{2\pi ijz}|^2\) is nonnegative and is at least \(c n\) for \(\|z\|\le1/m+1/M\), by the sine formula. Thus
\[
 \sum_{|\xi|<n}|\widehat{\nu_A}(\xi)|^2
 \ \ge\ \mathbb E F_n((X-Y)/P)\ \gg\ m/h .
\]
Hölder on these \(O(m)\) frequencies gives \(\|\widehat{\nu_A}\|_q\gg m^{1/q}/\sqrt h\) for \(q>2\). At \(a=3/5,\ q=3\) the exponent in \(m\) is \(1/30\). For any other prescribed \(2<q<4\), choose \(1/2<a<2/q\). This proves the claimed failure of Fourier restriction for the normalized indicator, even when its nontranslation affine pair estimates hold uniformly.

## Large contributions at doubled frequencies

We can impose one more positive-probability event when choosing the thinned tags. Write \(H=\lambda|V|=m^a\). At every frequency \(r\), the unnormalized Fourier sum \(S_r=\sum_{x\in V}B_x e^{-2\pi i rx/m}\) uses independent Bernoulli \(\lambda\) bits. For any \(r\), choose the real or imaginary coordinate so that its coefficients \(b_x\) satisfy \(\sum b_x^2\ge |V|/2\). The scalar sum \(Y=\sum b_x B_x\) obeys, with absolute constants,
\[
 \sup_z\Pr(|Y-z|\le w)\ll w/\sqrt H+\exp(-w^2/4)
 \quad(w\ge1).
\]
Indeed \(\lambda<1/2\) for large \(m\). On \(|t|\le1\), the product characteristic function has modulus at most \(\exp(-cHt^2)\), by \(1-\cos(tb_x)\gg t^2b_x^2\) and \(|1-\lambda+\lambda e^{itb_x}|^2=1-2\lambda(1-\lambda)(1-\cos(tb_x))\). Majorize the interval indicator by \(e^{1/2}\exp(-(Y-z)^2/(2w^2))\) and use the Gaussian Fourier integral. The part \(|t|\le1\) costs \(O(w/\sqrt H)\), and outside it the Gaussian tail costs \(O(e^{-w^2/4})\). This estimate allows any deterministic mean for the Fourier sum.

Take \(w=c_1\sqrt H\) with \(c_1\) a sufficiently small absolute constant. For each \(1\le r\le m/16\), the chance that either \(|S_r|\) or \(|S_{2r}|\) is at most \(w\) is below \(1/20\) for large \(m\). By linearity of expectation and Markov, with probability at least \(9/10\) at least half of these \(r\) pass both tests. Intersect with the size, affine, and optional energy events above, taking the energy exceptional probability at most \(1/4\). On the selected tags, both normalized magnitudes on the passing pairs exceed \(c_2/\sqrt h\).

These low coefficients pass through both lifts. For tags \(U\) at modulus \(m\), the full untrimmed circle mask at frequency \(k\) has coefficient
\[
   e^{-\pi i k/m}\operatorname{sinc}(\pi k/m)\widehat{\nu_U}(k),
   \qquad \operatorname{sinc}(z)=\sin(z)/z .
\]
The grid and trim error on prime \(Q\) is \(O((m+|k|)/Q)\), by the total variation of the untrimmed weighted mask times the exponential and the lost grid mass. At each \(k\) the random centered Fourier error has variance \(O(m/(hQs))\), by affine-pair sampling as in the two-lift proof. Union bounding over \(O(m)\) modes, the probability that the first lift changes any such coefficient from its deterministic mask by more than \(c_3/\sqrt h\) is \(O_{c_3}(m^2/(Ms_1))=o(1)\). In the second lift it is \(O_{c_3}(mh/(P\rho_1s_2))=o(1)\). Both grid errors are \(o(1/\sqrt h)\). The two sinc magnitudes have a positive absolute lower bound for \(1\le k\le m/8\), and the observed mass normalizations are \(1+o(1)\). Choose \(c_3\) small relative to \(c_2\). On one realization satisfying all previous requirements, \(\gg m\) passing frequency pairs now have both final magnitudes \(\gg1/\sqrt h\).

Consequently the absolute sum in (*) is \(\gg m/h^{3/2}\). At \(a=3/5\) this is \(\gg m^{1/10}\). Fourier inversion identifies the full signed sum, including its constant coefficient one, with the normalized progression count. Since only the \(\alpha P\) constant progressions survive, the full signed sum is \(1/(P\alpha^2)\), proving (*).

## The remaining distinction

This obstruction has a visible translation signature. If \(R_A\) is the normalized difference count, its mass on \(\|d/P\|\le1/m+1/M\) is at least \(1/h\). Hölder gives \(\|R_A\|_p\gg_p m^{1-a-1/p}\). Thus this particular choice cannot satisfy a uniform \(p\)-th translation moment for \(p>1/(1-a)\).

In the opposite direction, any cap satisfying \(\|R_A\|_p\le e^{Kp}\) for all \(p\ge1\) has, on every origin-centered arithmetic progression of frequencies of length \(2n+1<P/2\) and arbitrary nonzero frequency step,
\[
    \sum_{|j|\le n}|\widehat{\nu_A}(jd)|^2
        \le 2e^{Kp}(2n)^{1/p}
        \le \exp(O_K(\sqrt{\log(2+n)}))
\]
on optimizing \(p\ge1\). Indeed the Fejér kernel \(F_{2n}\) majorizes half the Fourier weights on this window, and its physical \(L^{p/(p-1)}\) norm is at most \((2n)^{1/p}\) by its mean one and its supremum \(2n\). Consequently a restriction argument using **both** the affine and the translation assumptions must control frequency sets spread beyond a single short progression. The universal progression count remains open.
