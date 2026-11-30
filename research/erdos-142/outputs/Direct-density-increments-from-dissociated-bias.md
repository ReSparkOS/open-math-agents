# Direct density increments from dissociated Fourier bias

**PROVED ON PAPER.** A finite abelian group carries uniform probability. Write \(f\ge0\), \(\mathbb E f=1\), and \(a_\gamma=|\mathbb E f\overline\gamma|\). For \(f=1_A/\alpha\), an average of \(f\) at least \(1+u/8\) on a translate means that the actual density of \(A\) there is at least \((1+u/8)\alpha\).

Use the chord-radius convention \(B(J,s)=\{x:|1-\gamma(x)|\le s\text{ for all }\gamma\in J\}\). A character family is dissociated if its only trivial signed product with exponents in \(\{-1,0,1\}\) has all exponents zero. Its signed span consists of all such products, including the trivial character.

## A density increment or a small generating set

**PROVED ON PAPER.** Fix \(0<u,\rho\le1\) and put
\[
r=\left\lceil 6u/\rho+\log(32/u)\right\rceil,\qquad
s_0=\sqrt{u/(256r)}.
\]
At least one of these conclusions holds.

1. There is a fixed nonempty family \(J\) of at most \(r\) characters such that, at every radius \(0<s\le s_0\), some translate of \(B(J,s)\) has average of \(f\) at least \(1+u/8\). In particular a regular such box has radius in \([s_0/2,s_0]\).
2. All characters with \(a_\gamma\ge\rho\) belong to the signed span of a dissociated family of size strictly less than \(u/\rho^2\).

The mechanism gives a useful stronger premise for conclusion 1. It is enough to have any dissociated family of nontrivial characters with \(a_\gamma\ge\rho\) on it and squared mass \(\sum a_\gamma^2\ge u\).

**Proof.** A single nontrivial character with \(a_\gamma\ge u\) gives conclusion 1. The normalized measure of its box has Fourier coefficient at least \(1-s^2/2\ge1/2\) there, by symmetry. The mean-zero function \(f*\mu_B-1\) then has a Fourier coefficient of modulus at least \(u/2\). Its \(L^1\) norm equals twice the mean of its positive part, so its supremum is at least \(u/4\).

Otherwise take a dissociated witness for the stronger premise. Stop adding its characters when their squared mass first reaches \(u\). The resulting set \(D\) satisfies
\[
u\le S=\sum_D a_\gamma^2\le u+u^2\le2u,\qquad
v=\sum_D a_\gamma\le S/\rho\le2u/\rho .
\]
Choose a unit phase for each character so its phased real part \(z_\gamma\) has \(\mathbb E f z_\gamma=a_\gamma\). Independently include \(\gamma\) in \(J\) with probability \(a_\gamma\), and let \(R_J=\prod_{\gamma\in J}(1+z_\gamma/4)\). Every \(R_J\) is positive and has Haar mean one by dissociation. Independence gives \(\mathbb E_J R_J=\prod_D(1+a_\gamma z_\gamma/4)\). Jensen under the probability density \(f\), followed by \(\log(1+x)\ge x-x^2\) for \(|x|\le1/2\), yields
\[
\log\mathbb E_J\mathbb E(fR_J)
\ \ge\sum_D\mathbb E\big[f\log(1+a_\gamma z_\gamma/4)\big]
\ \ge 3S/16 .
\]
Since \(R_J\le(5/4)^{|J|}\), the contribution from \(|J|>r\) is bounded by
\[
e^{-r}\mathbb E_J(5e/4)^{|J|}
\le \exp(-r+(5e/4-1)v)\le u/32.
\]
Consequently some \(|J|\le r\) satisfies \(\mathbb E(fR_J)\ge1+5u/32\). The empty family has correlation one, so this \(J\) is nonempty.

For \(H(t)=\log(1+\cos t/4)\), direct differentiation gives \(|H''|\le4/9<1\). For \(y\in B(J,s)\), every angle in its principal range is at most \(2s\) in absolute value when \(s\le1\). Taylor's inequality applied to the symmetric pair \(x+y,x-y\), and the arithmetic-geometric mean inequality, give
\[
 (R_J*\mu_B)(x)\ge e^{-2rs^2}R_J(x).
\]
Thus \(\langle f*\mu_B,R_J\rangle\ge(1-u/128)(1+5u/32)\ge1+u/8\). As \(R_J\) has Haar mean one, this proves the direct increment. The usual Bohr regularization lemma supplies a regular radius for the same frequency set. [Raghavan, Appendix A, Definitions A.1–A.2 and Lemma A.3](https://arxiv.org/html/2603.27045v3#A1)

Finally take a maximal dissociated subset of the nontrivial \(\rho\)-spectrum. Maximality puts the full spectrum in its signed span. If its squared mass is less than \(u\), it has size less than \(u/\rho^2\). Otherwise the argument above applies.

## Endpoint-weighted consequence

**PROVED ON PAPER.** Let \(g,h\) be two more probability densities, \(b_\gamma=|\widehat g(\gamma)|\), \(c_\gamma=|\widehat h(\gamma)|\), \(L_g=\mathbb E g\log g\), \(L_h=\mathbb E h\log h\). Suppose that some dissociated family \(D\) satisfies
\[
\sum_{\gamma\in D}a_\gamma^2 b_\gamma c_\gamma\ge\delta,\qquad 0<\delta\le1 .
\]
Put \(W=\sqrt{L_g L_h}\), \(\rho=\sqrt{\delta/(8W)}\), and use \(u=\delta/2\) in conclusion 1. The original law \(f\) gains at least \(\delta/16\) on a translated regular box of rank at most
\[
\left\lceil 3\sqrt{8}\,\sqrt{\delta}\,(L_g L_h)^{1/4}+\log(64/\delta)\right\rceil.
\]
In particular, fixed \(\delta\) and endpoint entropies at most \(K\) give rank \(O(1+\sqrt K)\).

To see this, entropy duality and dissociation give \(\sum_D b_\gamma^2\le4L_g\). Indeed the Haar mean of \(\prod_D(1+b_\gamma z_\gamma/2)\) is one when the phases align with \(g\). Testing relative entropy against this product and using the same log inequality gives \(L_g\ge\sum_D(b_\gamma^2/2-b_\gamma^2/4)\). Apply this also to \(h\), obtaining \(\sum_D b_\gamma c_\gamma\le4W\). The premise forces \(4W\ge\delta\), so \(0<\rho\le1\). Modes with \(a_\gamma<\rho\) contribute at most \(4W\rho^2=\delta/2\). The remaining modes have squared mass at least \(\delta/2\), since \(b_\gamma c_\gamma\le1\). The stronger premise of conclusion 1 now applies.

## A relative version inside a parent Bohr set

**PROVED ON PAPER.** Let \(B=B(\Gamma,\beta)\) be regular of rank \(d=|\Gamma|\ge1\), with \(0<\beta\le2\). Let \(\varnothing\ne A\subseteq B\), with relative density \(\alpha=|A|/|B|\). Write \(a_\gamma=|\widehat{\mu_A}(\gamma)|\), where \(\mu_S=1_S/\mathbb P(S)\) is the uniform probability density on \(S\) relative to global Haar. Keep \(u,\rho,r,s_0\) as above, and define
\[
\ell=\left\lceil r+\log_2(128/u)\right\rceil,\qquad
\kappa=\frac{u}{25600d},\qquad s_*=\min(\kappa\beta,s_0).
\]
Choose a regular \(T=B_\tau=B(\Gamma,\tau\beta)\) with \(\kappa/(2\ell)\le\tau\le\kappa/\ell\), and let \(\Delta=\{\gamma:|\widehat{\mu_T}(\gamma)|>1/2\}\). Either of the following conclusions suffices.

1. Some \(J\) of size at most \(r\) gives, for every \(0<s\le s_*\), a translate of \(B(\Gamma\cup J,s)\) with density of \(A\) at least \((1+u/8)\alpha\). A regular choice has \(s\ge s_*/2\).
2. There is a family \(D\) with \(|D|<u/\rho^2\) such that \(\{\gamma:a_\gamma\ge\rho\}\subseteq\Delta\cdot\operatorname{Span}(D)\). For every \(0<\eta\le1\), the full \(\rho\)-spectrum obeys \(|1-\gamma(x)|\le\eta\) throughout a regular Bohr set of rank at most \(d+|D|\) and radius at least
\[
\frac12\min\left(\frac{\eta\,\tau\beta}{800d},
                         \frac{\eta}{2\max(1,|D|)}\right).
\]

**Proof.** Take a maximal subset \(D\) of the nontrivial \(\rho\)-spectrum such that every nonempty signed product of distinct members misses \(\Delta\). The identity belongs to \(\Delta\), and \(\Delta\) is closed under inversion. If adding a character fails, the offending signed product uses that character with coefficient \(+1\) or \(-1\). Solving for the character proves the claimed covering. If \(\sum_D a_\gamma^2<u\), its cardinality is already small enough.

For the annihilation assertion, take \(x\in T_{\eta/(800d)}\). The inclusion \(T+x\subseteq T_{1+\eta/(800d)}\) and regularity give
\[
\|\mu_T(\cdot-x)-\mu_T\|_1
\le 2\bigl(|T_{1+\eta/(800d)}|/|T|-1\bigr)\le\eta/4 .
\]
Comparing the Fourier coefficients of these two measures gives \(|1-\chi(x)|\le\eta/2\) for \(\chi\in\Delta\). Enforcing the individual chord bound \(\eta/(2\max(1,|D|))\) on \(D\) adds at most \(\eta/2\) for every signed product. Regularize the common radius for \(\Gamma\cup D\) once.

Suppose now that \(\sum_D a_\gamma^2\ge u\). If some member has \(a_\gamma\ge u\), choose that singleton and \(R_J=1+z_\gamma/4\). Its correlation under \(\mu_A\) is at least \(1+u/4\). Otherwise use the same stopping, thinning, Jensen and truncation argument as above, with \(f=\mu_A\), to find \(J\subset D\) of size at most \(r\) and \(\mathbb E(\mu_A R_J)\ge1+5u/32\). These steps require only the aligned single-character expectations of the original law.

Let \(E=B_{1+2\kappa}\), \(\nu=\mu_E*\mu_T^{(*\ell)}\), and \(B'=B(\Gamma\cup J,s)\) for \(0<s\le s_*\). The triangle inequality for chords gives
\[
 (B+B')-\ell T\subseteq E,\qquad
 \nu(x)=1/\mathbb P(E)\quad(x\in B+B').
\]
Indeed \(B'\subseteq B_\kappa\), \(\ell\tau\le\kappa\), and \(\ell T\) denotes the sumset of \(\ell\) copies of \(T\). Consequently \(\mathbb E(1_{B+B'}R_J)\le\mathbb P(E)\mathbb E(\nu R_J)\).

Every nonconstant term of the expansion of \(R_J\) is a signed product outside \(\Delta\), with \(|\widehat\nu|\le2^{-\ell}\) there. The sum of absolute coefficients before collecting equal frequencies is at most \((5/4)^r\). Hence \(\mathbb E(\nu R_J)\le1+2^{-\ell}(5/4)^r\le1+u/128\). The regularity of the original \(B\) gives \(\mathbb P(E)\le(1+200d\kappa)\mathbb P(B)=(1+u/128)\mathbb P(B)\).

The convolution \(1_A*\mu_{B'}\) is supported on \(B+B'\). Testing it against \(R_J\) and using symmetric smoothing therefore gives
\[
\frac{\|1_A*\mu_{B'}\|_\infty}{\alpha}
\ge\frac{e^{-2rs^2}(1+5u/32)}{(1+u/128)^2}
\ge 1+u/8 .
\]
For the last inequality, \(e^{-2rs^2}\ge1-u/128\) and \((1+u/128)^{-2}\ge1-2u/128\). The resulting lower bound is at least \((1+5u/32)(1-3u/128)\ge1+u/8\) for \(u\le1\). This establishes a relative-density increase even if the maximizing translate meets the boundary of \(B\). All losses in the two output radii are explicitly polynomial in the displayed parameters and the reciprocal parent radius.

**Scope.** Earlier project arguments thin with probability \(a_\gamma^2\) under a cubic-mass hypothesis. Here thinning with probability \(a_\gamma\) after truncating the squared mass gives a rank bound in terms of the original bias threshold. The endpoint weights provide such a threshold in the global theorem when a dissociated part carries a fixed share. The local statement gives the corresponding increment under relative independence of the original bias modes. Raghavan's integer iteration uses the spectrum of an auxiliary almost-period set \(X\). Applying the local theorem to \(X\) gives a possible increase for \(X\). An improvement to the integer exponent would still require a way to transfer the relevant weighted gain to the original \(A\) or to preserve it under the smaller set of spectral constraints. [Earlier cubic-mass argument](Inhomogeneous-products-and-direct-density-increments.md) · [Weighted cubic-mass selection](Direct-density-increment-from-dissociated-cubic-mass.md) · [Raghavan, Proposition 4.2 and Lemma 4.10](https://arxiv.org/html/2603.27045v3#S4)
