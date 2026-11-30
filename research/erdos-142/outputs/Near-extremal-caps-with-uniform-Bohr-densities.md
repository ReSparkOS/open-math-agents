# The extremal problem can be restricted to sets with small Fourier coefficients and uniform density on large Bohr sets

**PROVED ON PAPER.** Write \(r_3(N)\) for the largest cardinality of an integer set in \([0,N)\) with no proper three-term arithmetic progression. Let \(N\to\infty\), and choose odd integers \(M\) with \(h=\log M\) satisfying
\[
 \log\log N=o(h),\qquad h=o(\log N).
\]
All logarithms below are natural. For every such \(N\) there is a set \(A\subseteq\mathbb Z/N\mathbb Z\) with **only constant modular progressions**, and
\[
 |A|\ \ge\ c M^{-2/3} r_3(N). \tag{1}
\]
Write \(\alpha=|A|/N\) and \(f=1_A/\alpha\). All Fourier coefficients use Haar probability. The same set can be chosen so that

1. \(\max_{\gamma\ne0}|\widehat f(\gamma)|=O(M^{-1/8})\);
2. for **every** translate \(B\) of **every** Bohr set of rank at most \(\log N\) and Haar measure at least \(M^{-1/4}\),
   \[
   \left|\frac{|A\cap B|}{\alpha |B|}-1\right|\le C M^{-1/60}.
   \tag{2}
   \]
   The statement even allows a different radius at each character. It holds simultaneously for any additional deterministic family of at most \(\exp(O((\log N)^2))\) subsets of that minimum size, including all ordinary arithmetic progressions of that size in \([0,N)\).

Constants in these asymptotic statements are absolute for the class of Bohr sets; the sufficiently-large threshold can depend on the constant for any added family. Sets with (2) can look very different on smaller neighborhoods. This is an existence theorem, with an explicit random construction conditional on any input progression-free set.

## Relation to the full asymptotic

Put \(L_*=\log(N/r_3(N))\). The integer upper bound in Raghavan's Theorem 1.4 gives \(L_*\gg(\log N/\log\log N)^{1/6}\). In particular \(\log\log N=o(L_*)\). Take \(\log\log N\ll h\ll L_*\) with both ratios tending to infinity in the indicated direction. Then the cyclic set in (1) obeys
\[
 L_*\ \le\ \log(N/|A|)\ \le\ L_*+\tfrac23 h+O(1)=(1+o(1))L_* . \tag{3}
\]
Here the left inequality uses that a cyclic cap gives an ordinary integer cap on taking representatives. For example \(h\sim(\log\log N)^2\) requires no knowledge of \(r_3(N)\). Thus one can restrict the search for the **leading logarithmic asymptotic of \(r_3(N)\)** to sets satisfying both (1)'s progression exclusion and (2), with all nonzero Fourier coefficients super-polynomially small in \(1/\log N\). More precisely, if \(U(N)\) is the maximum over cyclic caps satisfying the Fourier and density conditions with the constants furnished here, then \(c M^{-2/3}r_3(N)\le U(N)\le r_3(N)\). A bound \(U(N)\le N\exp[-g(N)]\) would give \(r_3(N)\le N\exp[-g(N)+(2/3)h+O(1)]\). This reduction gives no new numerical bound on \(U(N)\). In particular it does not improve the known exponent or coefficient. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1) · [Elsholtz–Hunter–Proske–Sauermann, integer lower bound](https://arxiv.org/abs/2406.12290)

For any proposed rank \(r\le\log N\) and chord radius \(0<\rho\le2\) satisfying \(r\log(8/\rho)=o(L_*)\), one can choose the scale \(h=o(L_*)\) large enough that every such Bohr set has mass at least \(M^{-1/4}\). Indeed the standard volume bound is \((\rho/8)^r\), by dilating the full radius-two Bohr set. These sets therefore rule out any fixed-factor increment throughout that range, even at the extremal logarithmic scale. This last statement chooses the extremal example **after** specifying the range; (2) specifies exactly what holds simultaneously for a fixed choice of \(h\). [Bohr volume, Proposition A.4](https://arxiv.org/html/2603.27045v3#A1)

## A fixed-power version for the upper-bound exponent

**PROVED ON PAPER.** The density can also be traded for stronger numerical hypotheses. Let \(V(N)\) be the largest size of a cyclic progression-free set satisfying, with its **own** density \(\alpha\) and \(f=1_A/\alpha\),
\[
 \max_{\gamma\ne0}|\widehat f(\gamma)|\le\alpha^{1/5},\qquad
 \left|\frac{|A\cap B|}{\alpha|B|}-1\right|\le\alpha^{1/100}
 \quad \bigl(\operatorname{rank}(B)\le\log N,\ |B|/N\ge\alpha^{2/5}\bigr)
\]
for all Bohr translates \(B\). For all sufficiently large \(N\),
\[
 c\left(\frac{r_3(N)}{N}\right)^9 \ \le\ \frac{V(N)}{N}\ \le\ \frac{r_3(N)}{N}. \tag{4}
\]
In particular an upper bound \(V(N)\le N\exp[-c_1\sqrt{\log N}]\) for this subclass would imply the same logarithmic power for the full integer extremal problem, with a possibly smaller constant. This does not assert that estimate for the subclass.

To obtain (4), choose the nearest odd \(M\) to \(\exp(12L_*)\). The cited bounds give \(\log\log N\ll L_*\ll\log N\) with ratios tending to infinity. The same construction gives \(L_A=\log(1/\alpha)\le9L_*+O(1)\). In the Fourier Bernstein estimate replace \(M^{-1/8}\) by \(M^{-4/25}\). Its exponent has size \(M^{1/3-8/25}=M^{1/75}\) up to an absolute factor. For the Bohr estimates use \(\theta\ge M^{-31/100}\) and relative error \(M^{-1/100}\). The Chernoff exponent has size at least a constant times \(M^{1/3-31/100-2/100}=M^{1/300}\), enough for the same simultaneous test. The boundary error from the omitted residue tail is negligible. With \(h=12L_*+o(1)\), the Fourier bound is \(O(e^{-1.92L_*})\le\alpha^{1/5}\), \(M^{-31/100}\le\alpha^{2/5}\), and the relative error is \(O(e^{-0.12L_*})\le\alpha^{1/100}\). This proves (4). The factor nine was chosen for simple strict margins.

The tradeoff has an inherent boundary for this particular random construction. All retained fibres have equal sizes. A low-complexity test that reads the outer residue pattern can distinguish the result on smaller scales, and the regularity hypotheses above specify their cutoffs explicitly.

## Construction with independent translations in the residue classes

Let \(Q=\lfloor N/M\rfloor\) and \(k=\lfloor Q/2\rfloor\). Partition \([0,N)\) into at most \(\lceil N/k\rceil\) intervals of length at most \(k\), and intersect an integer maximum set with them. The largest intersection, after translation, gives a cap \(T\subseteq[0,k)\) with \(|T|\ge r_3(N)/\lceil N/k\rceil\ge c r_3(N)/M\). It is also a cap modulo \(Q\): the absolute value of \(u+w-2v\) for its points is strictly less than \(Q\). Write \(\beta=|T|/Q\).

Independently for each tag \(j\in[0,M)\), activate it with probability \(q=M^{-2/3}/4\). Independently choose a uniform \(v_j\in\mathbb Z/Q\mathbb Z\). An active tag contributes the \(|T|\) sites
\[
 \{ j+M u:0\le u<Q,\ u-v_j\bmod Q\in T\}.
\]
All sites lie in \([0,MQ)\subseteq[0,N)\). No independence among the inner sites of a single tag is required.

Call the tags safe when every triple of active tags satisfying \(i+k-2j\equiv 0,N,\) or \(-N\bmod M\) has all tags equal. At most \(3M^2\) ordered triples with distinct entries can violate this, each of probability \(q^3\). At most \(9M\) with precisely two distinct entries can violate it, each of probability \(q^2\): for a fixed repeated-entry pattern, one tag determines the other, using invertibility of two modulo odd \(M\). The probability of an unsafe tag set is at most \(3M^2q^3+9Mq^2=3/64+o(1)\). Hence the safety condition has positive probability jointly with every event of probability \(1-o(1)\) established below. No deletions are necessary.

If \(x+z=2y\bmod N\) for chosen sites, their integer residual belongs to \(\{-N,0,N\}\). Safety forces all three tags to coincide. In that fibre write the sites as \(j+Mu,j+Mv,j+Mw\). If \(M\nmid N\), the residual can only be zero. If \(M\mid N\), then \(N=MQ\) and the residual divided by \(M\) belongs to \(\{-Q,0,Q\}\). In either case \(u+w=2v\bmod Q\), and the translated cyclic cap forces the three sites to coincide. This proof includes repeated endpoints and even ambient orders.

**LEAN-CHECKED.** The theorem `ScrambledFiberCap.assembled_threeAPFree` proves the modular progression exclusion for every admissible modulus, safe tag set and collection of translated cyclic fibres. Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` reports only `propext`, `Classical.choice` and `Quot.sound`. The probability and extremal-size estimates are proved on paper. [Lean certificate](ScrambledFiberCap.lean)

## Simultaneous density and Fourier estimates

Let \(B\) be a deterministic test, \(\theta=|B|/N\ge M^{-1/4}\), and \(B_j=\{u:j+Mu\in B,\ 0\le u<Q\}\). The contribution from tag \(j\), divided by \(|T|\), is an independent variable in \([0,1]\) of mean \(q|B_j|/Q\). Thus their sum \(S_B\) has mean
\[
 \nu_B=\frac qQ\,|B\cap[0,MQ)|=(1+O(M/(N\theta)))\frac {q|B|}{Q}.
\]
It is \(\gg M^{1/12}\), uniformly in the indicated range. For independent variables in \([0,1]\) the two-sided multiplicative Chernoff bound gives \(\Pr(|S_B-\nu_B|>\epsilon\nu_B)\le2\exp(-\epsilon^2\nu_B/3)\) for \(0<\epsilon<1\). Take \(\epsilon=M^{-1/60}\). Its exponent is \(\gg M^{1/20}\), which dominates every fixed power of \(\log N\) by the hypothesis on \(h\). The boundary error \(M/(N\theta)=o(\epsilon)\). For the full group this also gives \(|A|=(1+O(\epsilon))qM|T|\), proving (1). Dividing the simultaneous estimates by the one for the full group gives (2).

There are at most \(N\) choices per character, at most \(N+1\) distinct frequency windows per radius, and \(N\) translations. Summing over ranks up to \(\log N\) gives \(\exp(O((\log N)^2))\) possibilities. The bound thus holds on all those neighborhoods even when the particular one used is selected after seeing \(A\).

For a nonzero character \(\gamma\), sum \(\overline{\gamma(x)}\) on \(A\), again dividing each tag contribution by \(|T|\). These independent complex variables have modulus at most one and total variance at most \(qM\). The expectation of their sum is \(qQ^{-1}\sum_{x<MQ}\overline{\gamma(x)}\), of absolute value at most \(qM/Q\) by orthogonality and the length of the omitted tail. Bernstein's inequality for the real and imaginary parts bounds the probability of a deviation greater than \(qM\,M^{-1/8}\) by \(4\exp(-c qM M^{-1/4})\). Union over all \(N-1\) characters costs \(o(1)\). Dividing by the observed \(|A|/|T|=(1+o(1))qM\) gives the Fourier bound. The preceding events all occur simultaneously with a safe tag set.

## What the Fourier test misses

**PROVED ON PAPER.** With \(h=o(L_*)\), the normalized progression mass is exactly \(N/|A|^2=o(1)\) since only diagonal triples occur; the last limit follows from the Behrend-scale lower bound and (1). Nevertheless a dissociated family contains at most \(\log_2 N\) characters, because all its subset sums are distinct. For any \((\log N)^{O(1)}\) such families, the total \(\sum |\widehat f(\gamma)|^2|\widehat f(2\gamma)|\) over **nonzero** frequencies in their union is \(o(1)\). On odd orders all three factors of each term are \(O(M^{-1/8})\). On an even order the only possible exception is the unique nonzero order-two frequency, which contributes at most \(O(M^{-1/4})\). The same estimate holds for a fractional cover of that total weight. This rules out deducing the [dissociated-frequency criterion](Direct-density-increment-from-dissociated-cubic-mass.md) from progression scarcity alone even for sets at the true extremal logarithmic scale.

Random translations of progression-free digit sets also occur in Shmerkin's construction of continuum Salem sets with no three-term progressions. The proof here gives a finite cyclic statement, a size comparison with \(r_3(N)\), and simultaneous control of a specified family of density tests. No priority claim is made. [Shmerkin, *Salem sets with no arithmetic progressions*](https://arxiv.org/abs/1510.07596)

**COMPUTED.** The finite referee reconstructs fibre sets, enumerates ordinary and wrapping modular triples, and checks how projected samples behave. The probability estimates and asymptotic comparison in (3) are proved on paper. [Finite referee](../work/phase18_scrambled_cap.py)

