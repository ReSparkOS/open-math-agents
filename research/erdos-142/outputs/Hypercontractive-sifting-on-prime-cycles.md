# Sifting estimates for arbitrary endpoints on prime cycles

**PROVED ON PAPER.** Fix a positive integer \(m\), \(d=m^3\), \(b=100m^2\), and any prime \(P>b^{d+1}\). On \(G=\mathbb Z/P\mathbb Z\), put
\[
 \phi(z)=2\cos(2\pi z)+2\cos(4\pi z),\qquad
 \Phi(x)=(b^i x/P)_{0\le i<d}\in\mathbb T^d,\qquad
 \Psi(x)=\sum_{i=0}^{d-1}\phi(b^i x/P).
\]
Use normalized Haar measure throughout. Let \(f,g\) be any probability densities on \(G\), with \(\|f\|_\infty\le e^k\) and \(\|g\|_\infty\le e^\ell\). For independent \(X,Y\) of laws \(f,g\),
\[
 \Pr[\Psi(X-Y)\ge t]\le
 \exp(-\lambda t+16d\lambda^2+16u^2k+16v^2\ell).                         \tag{1}
\]
Here \(0<u,v\le1/4,\ \lambda=uv\). For each \(w\in\{u,v\}\), let \(q_w\) be the largest even integer at most \(1+1/(8w^2)\). Assume \(2q_w<b\) for both \(w\). These hypotheses hold for all sufficiently large \(m\) when \(u^2,v^2\) are fixed positive constants times \(1/m\).

## The one-coordinate estimate

**PROVED ON PAPER.** Convolution on \(\mathbb T\) with \(K_w=1+w\phi\) is positive for \(0\le w\le1/4\), with integral one. For \(h\ge0\) of mean one, each nonconstant Fourier coefficient is at most \(\|h-1\|_1\) in modulus. To see that \(\|h-1\|_1^2\le2\mathbb E(h\log h)\), take \(D=\{h\ge1\}\), \(z=|D|\), \(v=\int_Dh\). Jensen on \(D\) and its complement bounds the entropy below by \(v\log(v/z)+(1-v)\log((1-v)/(1-z))\). As a function of \(v\) this vanishes with zero derivative at \(z\) and has second derivative at least four, so is at least \(2(v-z)^2=\|h-1\|_1^2/2\). Endpoint cases follow by continuity or \(h=1\) almost everywhere. Since \(\phi\) has four nonzero coefficients of one,
\[
 \log\|K_w*h\|_2
 =\tfrac12\log\!\left(1+w^2\sum_{j=\pm1,\pm2}|\widehat h(j)|^2\right)
 \le4w^2\mathbb E(h\log h).
\]
For \(p=1+8w^2\le2\), Jensen's inequality under the law \(h\) gives \(\log\|h\|_p\ge(p-1)\mathbb E(h\log h)/p\ge4w^2\mathbb E(h\log h)\). Homogeneity and \(|K_w*h|\le K_w*|h|\) give the norm bound for real and complex functions. Applying the bound in each coordinate and the integral Minkowski inequality to move inner \(L^p\) norms past outer \(L^2\) norms proves that convolution by \(K_w^{\otimes d}\) contracts \(L^{1+8w^2}(\mathbb T^d)\) to \(L^2(\mathbb T^d)\). By symmetry and duality it also contracts \(L^2\) to \(L^{1+1/(8w^2)}\) for \(w>0\).

## Exact transfer of even moments

**PROVED ON PAPER.** Put \(D=\{-2,-1,0,1,2\}^d\) and \(j(c)=\sum_i c_i b^i\). If an integer vector \(z\) has \(\max_i |z_i|\le b-1\), then \(|j(z)|\le b^d-1<P\). If \(j(z)=0\), reduction modulo \(b\), division by \(b\), and repetition give \(z=0\). In particular \(j\) is injective on \(D\) modulo \(P\), by applying this observation to differences. The probability kernel
\[
 Q_w(x)=\prod_i(1+w\phi(b^i x/P))
\]
has Fourier coefficient \(w^{|\mathrm{supp}(c)|}\) at \(j(c)\) for \(c\in D\), and zero elsewhere. It follows that \(Q_u*Q_v=Q_{uv}\).

For arbitrary complex \(h\) on \(G\), put \(h_*(z)=\sum_{c\in D}\widehat h(j(c))\exp(2\pi i\,c\cdot z)\). By Parseval, \(\|h_*\|_{L^2(\mathbb T^d)}\le\|h\|_{L^2(G)}\). The polynomial \(W=K_w^{\otimes d}*h_*\) satisfies \(Q_w*h(x)=W(\Phi(x))\). For even \(q\) with \(2q<b\), every frequency of \(|W|^q=(W\overline W)^{q/2}\) has coordinate magnitudes at most \(2q\). No nonconstant frequency maps to zero modulo \(P\), so
\[
 \mathbb E_{x\in G}|W(\Phi(x))|^q=\int_{\mathbb T^d}|W(z)|^q\,dz.
\]
Take \(q=q_w\). Monotonicity of probability-space norms and the torus dual bound give \(\|Q_w*h\|_q\le\|h\|_2\). Duality back on \(G\) gives \(\|Q_w*f\|_2\le\|f\|_{q/(q-1)}\le e^{k/q}\). Since \(q>1/(8w^2)-1\) and \(w^2\le1/16\), \(1/q\le16w^2\).

For \(|z|\le1/2\), \(\log(1+z)\ge z-z^2\). Applying this with \(z=\lambda\phi\) proves \(e^{\lambda\Psi(x)}\le e^{16d\lambda^2}Q_\lambda(x)\). Markov's inequality, \(Q_\lambda=Q_u*Q_v\), symmetry and Cauchy–Schwarz prove (1). The endpoint laws on \(G\) were arbitrary.

**COMPUTED.** A small exact check illustrates the strict inequality \(2q<b\). In dimension two take the Fourier coefficients \(\widehat W(x,y)=(x+3)(2y+5)\) for \(-2\le x,y\le2\), and zero elsewhere. Expand \(W\overline W W\overline W\) by integer convolution. Its constant coefficient is 534811167. On the cycle of side 733 the fourth moment sums all coefficients with \(x+by=0\bmod733\). This gives the same 534811167 at \(b=9\), and 537820767 at \(b=8\). [Exact fourth-moment checker](../work/phase18_prime_sifting_transfer.py)

## Consequence for full correlation levels

**PROVED ON PAPER.** Suppose a family of sets \(A\subseteq G\) of density \(\alpha\) satisfies \(\log(2/\alpha)=\Theta(m)\) and, uniformly over \(t\ne0\),
\[
 \log R_A(t)=m^{-2}\Psi(t)+o(1),\qquad R_A(t)=P|A\cap(A+t)|/|A|^2.
\]
The companion construction supplies this hypothesis together with a progression deficit. [Cyclic endpoint construction](Cyclic-endpoint-model-with-a-progression-deficit.md)

Fix \(0<\zeta\le1,\ \sigma_0>1,\ 0<c_0<1\) with \(c_0\sigma_0>1\). For \(S_\sigma=\{t:R_A(t)\ge c_0\sigma\}\), call two endpoint sets successful when independent uniform choices have difference in \(S_\sigma\) with probability at least \(\zeta\). For every fixed \(C>0\), at all sufficiently large \(m\), the following statements hold.

* If both endpoint sets have densities at least \(e^{-Cm^2}\) and succeed at \(\sigma\ge\sigma_0\), then \(\sigma\le H_C\) for a constant independent of \(m,P\). The diagonal costs probability at most \(e^{Cm^2}/P=o(1)\); off the diagonal, success requires \(\Psi\ge m^2(\log(c_0\sigma)-o(1))\). Substitute \(u^2=v^2=\lambda=1/m\) in (1). Its exponent is at most \(m[-\log(c_0\sigma)+16+32C+o(1)]\).
* Against a fixed endpoint of density at least \(e^{-Cm^2}\), every successful set at \(\sigma\ge\sigma_0\) has density at most \(e^{-c_Cm^2}\). Put \(a=\frac12\log(c_0\sigma_0)>0\). Choose \(\delta>0\) with \(16\delta<a/4\), then \(J\ge1\) with \(16C/J<a/4\), then \(c_C>0\) with \(16Jc_C<a/4\). Take \(\lambda=\delta/m,\ u^2=J\lambda,\ v^2=\lambda/J\). If the first endpoint has log inverse density at most \(c_Cm^2\), (1) bounds nonzero success by \(e^{-\delta a m/4}\). The diagonal costs \(o(1)\).
* For every fixed \(H\ge\sigma_0\), all \(\sigma\in[\sigma_0,H]\) satisfy \(|S_\sigma|/P\ge e^{-O_H(m)}\). Take \(\kappa=B/m\) with \(4B>1+\max(0,\log(c_0H))\). Under \(Q_\kappa\) the mean and variance of \(\Psi\) agree with the product-torus estimates because the coordinate harmonics in these integrals have magnitude at most six. The mean is \(4\kappa d\) and the variance is at most \(16d\), since \(\int\phi=0,\ \int\phi^2=4,\ |\phi|\le4\). Chebyshev's inequality gives \(\Psi\ge(1/2+\max(0,\log(c_0H)))m^2\) with probability \(1-O_H(1/m)\). The point zero has probability \((1+4\kappa)^d/P=o(1)\). Since \(\mathbb E Q_\kappa^2=(1+4\kappa^2)^d\), Cauchy–Schwarz transfers the lower bound to Haar probability \(e^{-O_H(m)}\).

In particular, for a full level attained by a successful pair with both densities at least \(e^{-Cm^2}\), every successful replacement of one endpoint has size at most \(\exp(-\Omega_C(m^2))|S_\sigma|\). At these levels \(\log(2/\alpha)\log\sigma=O_C(m)\). This rules out an enlargement to within a factor \(\exp(O(\log(2/\alpha)\log\sigma))\) of the full correlation level. The density floors cover every fixed implicit constant in the global sifting step at \(p=O(\log(2/\alpha))\). The calculation leaves open the unrestricted integer upper bound and the cost of a direct density increment. [Raghavan, Lemma 3.3 and Proposition 4.2](https://arxiv.org/html/2603.27045v3)

## A direct increment of rank \(O(m)\) for the model

**PROVED ON PAPER.** The actual model above can simultaneously be chosen to have relative density at least \((e^{1/8}-o(1))\alpha\) on a translate of a regular Bohr set of rank \(k=\lceil m/4\rceil\) and radius bounded below by an absolute positive constant. This works on every prime in the theorem and also for the companion product of distinct primes at least 11, using its coordinate characters.

Write \(\phi_j(x)=\phi(\Phi(x)_j)\), \(s=1/m\), and \(F(x)=\prod_j(1-s\phi_j(x))\). The model trims \(F\) to \(F'=F1_{\{\log F\le50m\}}\) and independently selects each site with probability \(aF'(x)\), \(a=e^{-100m}\), obtaining density \(\alpha=(1+o(1))a\). On the first \(k\) characters choose a regular Bohr radius in \([r/2,r]\) with \(r=2\sin(\pi/24)\), and write \(B_*\) for the resulting Bohr set. Regularization in this interval follows from the standard Bohr regularity lemma. For every \(t\in B_*\), the first \(k\) phases lie within \(1/24\) of zero modulo one, hence \(\phi_j(t)\ge2\) there. [Raghavan, Lemma A.3](https://arxiv.org/html/2603.27045v3#A1)

Average translates against the nonnegative probability density \(\Omega(x)=\prod_{j<k}(1-\phi_j(x)/4)\). For fixed \(t\in B_*\), character orthogonality gives the exact identity
\[
 \mathbb E_x\Omega(x)F(x+t)
   =\prod_{j<k}(1+s\phi_j(t)/4)
   \ge (1+s/2)^k.                                                       \tag{2}
\]
Indeed \(\int\phi(z)\phi(z+h)\,dz=\phi(h)\); all coordinate frequencies in the integrand have magnitude at most four. Under the probability law proportional to \(\Omega(x)F(x+t)\), the first two moments of \(-s\Psi(x+t)\) also transfer exactly to the product torus, now using coordinate frequencies of magnitude at most eight. In that product law each unselected coordinate contributes mean \(4s^2\), by integrating \(-s\phi(1-s\phi)\). Each selected coordinate contributes at most \(4s\), and each variance is at most \(16s^2\). Consequently the mean is at most \(4ds^2+4ks=4m+O(1)\) and the variance at most \(16ds^2=16m\), uniformly in \(t\). Since \(\log F\le-s\Psi\), Chebyshev bounds the tilted mass lost above \(50m\) by \(O(1/m)\). Thus the left side of (2), with \(F'\) replacing \(F\), is at least \((1-O(1/m))(1+s/2)^k\).

Average (2) over uniform \(t\in B_*\). In the model's simultaneous rounding include the extra observable \(Y=\mathbb E_x\Omega(x)\mathbb E_{t\in B_*}1_A(x+t)\). Changing a single site changes \(Y\) by at most \(2^k/|G|\), because \(\Omega\le 2^k\). At tolerance \(|G|^{-1/4}\), the bounded-differences failure probability is at most \(2\exp(-2|G|^{1/2}/4^k)=o(1)\), and the tolerance is \(o(a)\). There is therefore a realization satisfying the full endpoint obstruction and \(Y\ge(e^{1/8}-o(1))\alpha\). As \(\Omega\) has mass one, one translate of \(B_*\) attains that density. The direct increment uses neither an enlarged endpoint nor an assumption that the coordinate phases on the prime cycle are independent.
