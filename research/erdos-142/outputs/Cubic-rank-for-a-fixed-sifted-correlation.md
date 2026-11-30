# A sifted correlation that needs cubic codimension

**PROVED ON PAPER.** For arbitrarily large \(L=\log(2/\alpha)\), there are genuine sets \(B\subset A\subset V=\mathbb F_3^d\) of densities \(\beta,\alpha\), with \(\log(1/\beta)=\Theta(L^2)\) and \(d=\Theta(L^3)\), having the following properties. All group averages use Haar probability, \(\mu_A=1_A/\alpha\), and \(R_f(t)=\mathbb E_x f(x)f(x+t)\). We abbreviate \(R_{\mu_A}\) to \(R_A\). Write \(H=R_A*R_B\).

1. The normalized progression count \(\mathbb E_{x,t}\mu_A(x-t)\mu_A(x)\mu_A(x+t)\) is at most \(e^{-2}+o(1)<1/2\), including the diagonal. The same holds for the signed expression \(\langle\mu_A*\mu_A,\mu_{-2\cdot A}\rangle\) printed in Lemma 3.2.
2. Take \(\sigma=3/2\), \(A_1=A_2=B\), \(S=\{t:R_A(t)\ge(127/128)\sigma\}\). Then \(\langle R_B,1_S\rangle=1-o(1)\) and \(\langle R_A,R_B\rangle=e^{1/2}+o(1)<2\sigma\). These are the success probability and both endpoint energy bounds of Raghavan's finite-field Lemma 3.3. The input moment satisfies \(\|R_A\|_m\ge9/8\) directly, with \(m=\Theta(L)\). The endpoint density is \(\alpha^{O(m+L)}\).
3. Although \(H(0)=e^{1/2}+o(1)\), averaging \(H\) on **any translate** of a subspace to obtain a value at least \(6/5\) requires codimension at least \((2\log(6/5)-o(1))d=\Omega(L^3)\). This remains true after any further convolution with a probability density.
4. Define \(K=\{x:\Pr_{y\in B}(x-y\in S)\ge1-2/128\}\). Write \(T=\log(381/256)\). Then
   \(\log(|S|/|K|)=(T^2+o(1))m^2=\Theta(L^2)\). Moreover \(\langle R_A,R_K\rangle<3=2\sigma\) for all sufficiently large \(m\), so both the original endpoint \(B\) and the enlarged endpoint \(K\) obey the energy bound.

The set \(X=\{0\}\) meets the size and approximation conclusions used from Theorem 3.4 for the prescribed constant error and convolution power. Its density is \(\exp[-\Theta(L^3)]\), above the required \(\exp[-O(L^4)]\) scale, and its normalized measure is the convolution identity. One can append arbitrarily many unrestricted coordinates and take \(X\) to be their full subspace. The codimension obstruction concerns this particular admissible pair of sifted endpoints. The existence of a more effective choice for the same \(A\), a direct density increment, and an integer Bohr-set analogue are separate questions. The sets \(A\) satisfy a progression deficit; they can contain nonconstant progressions. [Raghavan, Lemmas 3.2–3.3, Theorem 3.4 and proof of Proposition 3.1](https://arxiv.org/html/2603.27045v3#S3)

## The independent-coordinate calculation

**PROVED ON PAPER.** Let \(m\to\infty\), \(d=m^3\), \(s=1/m\), \(v=1/(2\sqrt m)\), and \(\chi=(2,-1,-1)\) on \(\mathbb F_3\) in residue order. Let
\[
 f=1-s\chi,\quad g=1+v\chi,\quad F=f^{\otimes d},\quad G=g^{\otimes d},
 \quad \tau=s^2v^2=1/(4d).
\]
The two nonconstant Fourier coefficients of \(f\) are both \(-s\), and those of \(g\) are \(v\). The one-coordinate identities are
\[
 R_f=1+s^2\chi,\qquad R_g=1+v^2\chi,\qquad R_f*R_g=1+\tau\chi.
\]
The ternary progression equation is \(x+y+z=0\). Hence the one-coordinate normalized progression count is the sum of the cubes of the Fourier coefficients, \(1-2s^3\). For \(F\) it is \((1-2s^3)^d\to e^{-2}\). For \(H_*=R_F*R_G\), \(H_*(0)=Z^d\to e^{1/2}\), where \(Z=1+2\tau\).

Under the probability density \(R_G\), the mean of \(R_F\) is \(Z^d\) and its second moment is \(Z_2^d\), where
\[
 Z_2=1+4s^2v^2+2s^4+2s^4v^2.
\]
Indeed \(\mathbb E\chi=0\), \(\mathbb E\chi^2=\mathbb E\chi^3=2\). Since \(Z_2/Z^2=1+O(s^4)\) and \(ds^4\to0\), \(R_F\to e^{1/2}\) in probability under \(R_G\).

If \(W\) has codimension \(k\), the absolute value of the average of \(H_*\) on any of its translates is bounded by
\[
  \sum_{\gamma\in W^\perp}\tau^{|\operatorname{supp}\gamma|}
  \le (1+2\tau)^k. \tag{1}
\]
Projection of the \(k\)-dimensional dual space onto \(k\) pivot coordinates is bijective. Each word has at least the support size of those coordinates, and \(0<\tau<1\). This also shows that (1) is sharp for the weighted example on coordinate subspaces through zero.

## Truncation at the required densities

**PROVED ON PAPER.** All comparisons below concern sufficiently large \(m\). Truncate the products by
\[
 F'=F1_{\{\log F\le10ds^2\}},\qquad
 G'=G1_{\{\log G\le10dv^2,\ -m^2\le\log F\le10ds^2\}}.
\]
The extra \(F\) conditions on \(G'\) will allow nested indicator sets. We claim
\[
 \mathbb E F'=1-o(1),\quad \mathbb E G'=1-o(1),\qquad
 \mathbb E R_{F'}R_{G'}=Z^d-o(1). \tag{2}
\]

For the third assertion, take the probability distribution proportional to \(F(x)F(x+t)G(y)G(y+t)\) under uniform \(x,y,t\). Its normalizing factor is \(Z^d\), and its coordinates are independent. At either of the two \(F\) sites the one-coordinate marginal density is \(f(1-sv^2\chi)/Z\); at either \(G\) site it is \(g(1+vs^2\chi)/Z\). These formulas follow by averaging the other three factors. Denote these two densities by \(f_*,g_*\). For large \(m\),
\[
 |f_*-1|\le4s,\qquad |g_*-1|\le4v.
\]
These bounds follow directly by expansion using \(|\chi|\le2\), \(Z=1+2s^2v^2\), and hold also for \(f,g\) without tilting. Under \(f\) or \(f_*\) the expectation of \(\log f\) is at most \(8s^2\), since \(\log f\le f-1\), \(\mathbb E(f-1)=0\) under Haar, and \(|f-1|\le2s\). The same bound with \(v,g\) holds under \(g,g_*\). The ranges of these logarithms have length at most \(6s,6v\). Hoeffding's inequality for the \(d\) independent coordinates gives vanishing exceptional probabilities at the respective upper thresholds \(10ds^2,10dv^2\), because \(ds^2=m\to\infty\) and \(dv^2=m^2/4\to\infty\).

For the extra cuts at a \(G\) site, both \(g\) and \(g_*\) put at least as much mass on the value \(\chi=2\) as uniform measure does, by the explicit formulas. The mean of \(\log f\) there is at most the mean of \(-s\chi\), hence at most zero. It is at least \(-8sv-8s^2\) since \(\log(1-s\chi)\ge-s\chi-2(s\chi)^2\) for large \(m\) and the density differs from one by at most \(4v\). Consequently the mean of the log product is at least \(-O(m^{3/2})\). The same bounded-variable inequality excludes both tails outside \([-m^2,10m]\) with probability \(o(1)\). Applying these estimates at the four sites and using a union bound proves the third part of (2). The unweighted-by-other-sites estimates under \(F\) and \(G\) prove the first two parts.

Pointwise positivity gives \(R_{F'}*R_{G'}\le H_*\) on every shift. Also \(\mathbb E R_G(R_F-R_{F'})=o(1)\) by (2) and \(0\le G'\le G\). The second-moment calculation and Markov's inequality thus give \(R_{F'}>1.55\) with probability \(1-o(1)\) under \(R_G\). Since \(R_{G'}\le R_G\) and its mass tends to one, the same success holds upon normalizing \(R_{G'}\).

## Rounding to actual nested sets

**PROVED ON PAPER.** Set \(M=3^d\), \(a=e^{-20m}\), \(b=e^{-20m^2}\). At each point \(x\) independently choose a uniform random number in \([0,1]\). Put \(x\) in \(A\) when it is at most \(aF'(x)\), and in \(B\) when it is at most \(bG'(x)\). These are valid probabilities. On the support of \(G'\), \(F'\ge e^{-m^2}\) and \(G'\le e^{(5/2)m^2}\); hence \(bG'\le aF'\) for large \(m\). Thus \(B\subset A\).

Here are details giving one realization where **all** required estimates hold together. Use raw indicators \(I_A,I_B\) temporarily. Changing one independent random number changes a density by at most \(1/M\), a raw autocorrelation at any fixed shift by at most \(2/M\), and either raw three-variable count in item 1 by at most \(3/M\). The bounded-differences inequality, with tolerance \(M^{-1/4}\) and a union bound over both densities, both lists of \(M\) correlations, and both three-variable averages, gives simultaneous deviations from their expectations of this size with probability tending to one. The tail bound per observable is at most \(2e^{-2\sqrt M/9}\), so the union bound is harmless.

It follows from (2) that the actual densities are \(\alpha=a(1-o(1))\), \(\beta=b(1-o(1))\). At each \(t\ne0\), independence of the two sites gives \(\mathbb E R_{I_A}(t)=a^2R_{F'}(t)\) and the corresponding identity for \(B\). After scaling by \(a^{-2},b^{-2}\), the additive errors are bounded by \(\delta=M^{-1/4}\max(a^{-2},b^{-2})=\exp[-\Omega(m^3)]\). At zero the Bernoulli diagonal gives a different formula, but every scaled raw correlation, including zero, is bounded by \(\max(a^{-2},b^{-2})=\exp[O(m^2)]\), and so are \(R_{F'},R_{G'}\). In the convolution sum for a fixed shift at most two terms involve an exceptional zero argument. Their total possible error is \(M^{-1}\exp[O(m^2)]\). All other errors together are bounded by \(\delta\exp[O(m^2)]\). Uniformly on \(V\) this gives
\[
 H=\frac{a^2b^2}{\alpha^2\beta^2}\big(R_{F'}*R_{G'}+o(1)\big)
 \le(1+o(1))H_*+o(1),\qquad H(0)=e^{1/2}+o(1).
\]
For success, off the zero shift \(R_A=(a/\alpha)^2(R_{F'}+O(\delta))\). The actual normalized density \(R_B\) on differences has integrated absolute distance \(o(1)\) from \(R_{G'}/(\mathbb E G')^2\), using the same off-zero estimate and the exceptional mass bound at zero. The \(1.55\) margin transfers the success claim to \(S\).

There is also a direct input moment check. From the truncation and off-zero rounding estimates, \(R_A\ge3/2\) with probability \(1-o(1)\) under \(R_G\); the exceptional zero has probability \((1+2v^2)^d/M=o(1)\). Cauchy–Schwarz and \(\mathbb E R_G^2=(1+2v^4)^d\le e^{m/8}\) show that this event has Haar probability at least \((1-o(1))e^{-m/8}\). Thus \(\|R_A\|_m\ge(3/2)e^{-1/8}(1-o(1))>9/8\).

On each nonconstant progression the three sites are distinct. The mean raw progression average for \(I_A\) is at most \(a^3\Lambda(F')+a/M\), since the expected diagonal contribution is \(a\mathbb E F'/M\le a/M\). In characteristic three the printed signed convolution in Lemma 3.2 counts the patterns \(x,y,x+y\), while progressions count \(x,y,-x-y\). Both weighted averages for \(F'\) agree because \(F'\) is even. In the signed count at most \(3M\) pairs have repeated sites, giving the raw upper bound \(a^3\Lambda(F')+3/M\). Dividing by \(\alpha^3\) and applying the concentration estimate gives both normalized counts at most \((1+o(1))\Lambda(F)+o(1)\), as required.

Finally average the pointwise bound on \(H\) on any translate of \(W\) and apply (1). If the result is at least \(6/5\), then \(k\log(1+1/(2d))\ge\log(6/5)-o(1)\). Further positive probability smoothing just averages translates of that same subspace. Since \(L=20m+O(1)\), the asserted cubic growth follows. This theorem constrains retaining the designated peak from fixed sifting witnesses. It does not supply a new bound on \(r_3(N)\).

## Size and energy of the enlarged endpoint

**PROVED ON PAPER.** Put \(W(x)=\sum_{i=1}^d\chi(x_i)\). Uniformly in every \(t\in V\),
\[
 (1-o(1))R_F(t)\le R_{F'}(t)\le R_F(t),\qquad
 \log R_F(t)=s^2W(t)+O(ds^4)=s^2W(t)+O(1/m). \tag{3}
\]
For the first bound use the independent-coordinate two-site law with density proportional to \(F(z)F(z+t)\). In coordinate \(i\) the marginal at either endpoint has density \(f(u)f(u\pm t_i)/R_f(t_i)\). This differs from 1 by at most \((4s+6s^2)/(1-s^2)\le(9/2)s\) for large \(m\). Hence the mean of the coordinate log height \(\log f\) is at most \(9s^2\), as \(\log f\le f-1\), \(|f-1|\le2s\) and its Haar mean is zero. Hoeffding bounds the chance of crossing the cutoff \(10ds^2\) at either site by \(2e^{-m/18}\) in total, uniformly in \(t\). The second bound in (3) follows by expanding each \(\log(1+s^2\chi)\). Since \(\min_t R_F(t)=(1-s^2)^d=\exp[-O(m)]\), the off-zero rounding error above is also relatively negligible, and
\(\log R_A(t)=s^2W(t)+o(1)\) uniformly off zero. At zero both scores exceed every fixed threshold for large \(m\). Consequently for every fixed \(\delta>0\) and all large \(m\),
\[
 \{W>(T+\delta)m^2\}\subseteq S\subseteq\{W>(T-\delta)m^2\}. \tag{4}
\]
The same inclusions hold uniformly for \(9/8\le\sigma'\le C\) on replacing \(T\) by \(\log((127/128)\sigma')\), for each fixed finite \(C\).

For the same random construction of \(A,B\), include the additional observables \(M^{-1}\sum_y I_B(y)1_{\{W(x-y)\ge j\}}\) simultaneously for all \(x\) and all possible integer thresholds \(j\). There are at most \(O(Md)\) of these. Each has bounded difference at most \(1/M\), so the earlier probability bound at tolerance \(M^{-1/4}\) still tends to one after adding them. Their expectations use \(bG'\) in place of \(I_B\). Upon dividing by \(\beta\) and using \(\mathbb E|G-G'|=o(1)\), each corresponding probability under uniform \(y\in B\) differs by \(o(1)\), uniformly in \(x,j\), from its value under the product law \(Y\) of density \(G\).

For fixed \(x\) the independent summands in \(W(x-Y)\) have range length 3 and total mean \(vW(x)\). Indeed \(\mathbb E_g\chi(x_i-Y_i)=v\chi(x_i)\). Thus \(s^2W(x-Y)\) concentrates about \(s^2vW(x)=W(x)/(2m^{5/2})\): its probability of error above any fixed \(\delta>0\) is at most \(2\exp(-2\delta^2m/9)\), uniformly in \(x\). Combining this with (4) and the uniform translate comparison gives
\[
 \{W>2(T+2\delta)m^{5/2}\}\subseteq K
 \subseteq\{W>2(T-2\delta)m^{5/2}\} \tag{5}
\]
for all sufficiently large \(m\). This argument works for any fixed interior probability cutoff, in particular also for \(127/128\).

Under Haar measure the number of zero coordinates is \((W+d)/3\), a \(\operatorname{Bin}(d,1/3)\) variable. For \(a>0\) fixed and \(j=2\) or \(5/2\), the probability that \(W>a m^j\) is
\[
 \exp\left[-(a^2/4+o(1))m^{2j-3}\right].
\]
Indeed the first permitted zero proportion is \(1/3+(a/3)m^{j-3}+O(1/d)\). For a binomial probability at that proportion \(z\), Stirling's formula gives logarithm \(-dD(z\|1/3)+O(\log d)\); this point also bounds the entire upper tail up to the factor \(d+1\), since it is past the mode. Here \(D(1/3+u\|1/3)=9u^2/4+O(|u|^3)\). Now (4), (5) and then \(\delta\downarrow0\) give
\[
 \log(M/|S|)=(T^2/4+o(1))m,\qquad
 \log(M/|K|)=(T^2+o(1))m^2.
\]
In particular \(|S_{\sigma'}|/M\ge e^{-O_C(m)}\) uniformly for \(9/8\le\sigma'\le C\), by applying the fixed upper endpoint threshold in (4). By the success already proved, \(K\) also contains a proportion \(1-o(1)\) of \(B\), by Markov's inequality for the failure probability averaged over \(x\in B\).

**PROVED ON PAPER.** To bound the energy of \(K\), let \(T_s h=(1-s)\mathbb E h+s h\) in one ternary coordinate and take the tensor product in all coordinates. For any nonnegative one-coordinate \(h\) of mean 1, one has \(h\le3\) and \(\operatorname{Ent}(h)=\mathbb E h\log h\ge\operatorname{Var}(h)/6\). This follows from the second derivative \(1/u\ge1/3\) of \(u\log u-u+1\) on \((0,3]\) and continuity at zero. Thus
\[
 \|T_sh\|_2^2=1+s^2\operatorname{Var}(h)\le e^{6s^2\operatorname{Ent}(h)}
 \le \|h\|_r^2,\qquad r=(1-3s^2)^{-1}.
\]
The last inequality is Jensen applied to \(h^{r-1}\) in the probability measure \(h\); by homogeneity the norm comparison holds at every mean. For large \(m\), \(r\le2\), so this bound tensorizes by successive application and Minkowski's mixed-norm inequality \(\|\cdot\|_{L_y^2(L_x^r)}\le\|\cdot\|_{L_x^r(L_y^2)}\). The convolution kernel with Fourier multipliers \(s^{2|\operatorname{supp}\gamma|}\) is \(R_F\), so
\[
 \langle R_F,R_K\rangle=\|T_s^{\otimes d}\mu_K\|_2^2
 \le (|K|/M)^{-6s^2}.
\]
Off zero \(R_A\le(1+o(1))R_F\). The contribution at zero to the actual energy is \(1/(M\alpha(|K|/M))=o(1)\). Hence \(\limsup\langle R_A,R_K\rangle\le e^{6T^2}<3\): \(e^{2/5}>381/256\) by the first four terms of its series, so \(6T^2<1\). This supplies the same energy ceiling as for \(B\). Both endpoint energies can therefore coexist with a loss of order \(L^2\) in the logarithm of the enlarged endpoint's size relative to \(S\), for these specific eligible witnesses.

**COMPUTED.** The exact verifier checks the one-coordinate AP, energies, marginal densities and conditional means with rational weights; it separately checks the subspace bound in dimension four. The trimming, indicator rounding and enlarged-endpoint theorems are asymptotic and proved on paper. [Rational checker](../work/phase18_cubic_sift_referee.py)
