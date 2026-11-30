# Cubic Bohr rank for a fixed sifted correlation on a prime cycle

**PROVED ON PAPER.** In the prime cyclic endpoint construction, retaining a fixed increase of the sifted correlation on a Bohr set of inverse-polynomial radius requires \(\Omega(L^3)\) frequencies. The frequencies may be chosen after seeing the sets, and the Bohr set may be irregular and translated. There is a matching construction with \(O(L^3)\) frequencies and positive constant radius. A separate conclusion below counts the number of generators behind a regular cut given by polynomially many short words.

## Statement and input

Put \(d=m^3,\ b=100m^2\), with \(m\) a positive integer tending to infinity. Take a prime \(P>b^{d+1}\), and write \(G=\mathbb Z/P\) with Haar probability. The existing construction gives actual sets \(A,B\) of densities \(\alpha,\beta\) satisfying

\[
 L=\log(2/\alpha)=100m+O(1),\qquad \log(1/\beta)=25m^2+o(1).
\]

Their progression and endpoint conclusions include normalized progression mass of \(A\) at most \(e^{-2}+o(1)\), an \(m\)-th correlation norm above \(9/8\), and success probability \(1-o(1)\) for the two equal endpoints \(B\) at level \(\sigma=2\), with endpoint energy \(e+o(1)<2\sigma\). The theorem below concerns the particular sifted correlation

\[
 H=R_A*R_B,\qquad R_A(t)=\mathbb E_x\mu_A(x)\mu_A(x+t),\quad
 \mu_A=1_A/\alpha .
\]

The assertions about the input and the truncation estimates used below are from the [cyclic endpoint construction](Cyclic-endpoint-model-with-a-progression-deficit.md). The finite-field version uses codimension and a pivot-coordinate bound on actual subspaces. [Finite-field theorem](Cubic-rank-for-a-fixed-sifted-correlation.md)

Write \(B(\Gamma,\rho)=\{x:\|\gamma x/P\|_{\mathbb R/\mathbb Z}\le\rho\ \forall\gamma\in\Gamma\}\), and let \(r=|\Gamma|\). For every fixed \(C>0\) and \(0<\eta<e-1\), for \(m\) sufficiently large, the following holds:

\[
 \rho\ge m^{-C},\qquad
 \mathbb E_{x\in z+B(\Gamma,\rho)} H(x)\ge 1+\eta
 \quad\Longrightarrow\quad r\ge c_{C,\eta}d.                         \tag{1}
\]

This holds with any further convolution of \(H\) by a probability measure. The statement also permits individual radii \(\rho_\gamma\ge m^{-C}\). Taking all \(d\) natural frequencies \(b^j\), with a sufficiently small positive constant radius depending only on \(\eta\), attains \(H>1+\eta\) everywhere on the centered Bohr set. The result concerns a prescribed pair of eligible endpoints and a fixed peak threshold. Other endpoint selections and direct increments of \(A\) are separate questions.

## The actual correlation is uniformly close to an explicit product

Put \(e(t)=\exp(2\pi i t)\),
\(\phi(t)=e(t)+e(-t)+e(2t)+e(-2t)\), and
\[
 \phi_j(x)=\phi(b^jx/P),\quad \Psi(x)=\sum_{j<d}\phi_j(x),\quad
 \tau=1/(4d),\quad H_*(x)=\prod_{j<d}(1+\tau\phi_j(x)).
\]
The cyclic input proof uses \(s=1/m,\ v=1/(2\sqrt m)\). Uniformly off zero it gives \(R_A=(1+o(1))R_F\) and \(R_B=(1+o(1))R_{G_0}\), where \(R_F=\prod(1+s^2\phi_j)\) and \(R_{G_0}=\prod(1+v^2\phi_j)\). The vectors \(w\in\{0,\pm1,\pm2\}^d\) give distinct frequencies \(\gamma(w)=\sum_j w_jb^j\bmod P\), by the size bound and reduction modulo \(b\). Multiplying Fourier coefficients under convolution gives \(R_F*R_{G_0}=H_*\) exactly.

In the convolution for any single shift, at most two terms involve a zero argument of \(R_A\) or \(R_B\). The actual and comparison factors there are bounded by \(\exp(O(m^2))\), using \(R_A(0)=1/\alpha\), \(R_B(0)=1/\beta\) and the displayed product bounds. Their total error is at most \(P^{-1}\exp(O(m^2))=o(1)\), uniformly. The other nonnegative terms have relative error \(o(1)\) and sum to at most \(H_*\le(1+4\tau)^d\le e\). Thus
\[
                   \|H-H_*\|_\infty=o(1),\qquad H(0)=e+o(1).       \tag{2}
\]
For the matching \(d\)-frequency example in (1), restrict every natural phase to distance at most \(\rho_\eta\) from zero. Continuity of \(\phi\) at zero and \(\phi(0)=4\) allow \(\phi_j(x)\ge 4c\) there with \(\log(1+\eta)<c<1\). Then \(H_*(x)\ge(1+c/d)^d>1+\eta\) with a fixed margin for large \(d\).

## Smoothing an arbitrary Bohr set from above

Identify a set with its indicator in convolution. For \(D=B(\Gamma,\rho)\), let \(D_2\) double all radii, allowing radii larger than \(1/2\). There is an absolute constant \(C_0\) with
\[
                         |D_2|\le C_0^r |D|.                       \tag{3}
\]
Indeed, cover each doubled coordinate arc by at most \(C_0\) intervals of length at most its original radius. Points in one product box have differences in \(D\), so each box contains at most \(|D|\) points of the group. Similarly, partitioning the whole image torus into boxes gives \(\mu(B(\Gamma,h))\ge\lceil1/h\rceil^{-r}\) for \(0<h<1/2\).

For any fixed \(0<\epsilon<1/4\) there exists a nonnegative probability density \(K\) with at least \(1-\epsilon\) of its mass in \(D\), whose Fourier support comprises words \(\sum_{\gamma\in\Gamma}n_\gamma\gamma\) with \(\sum|n_\gamma|\le T\). If \(r\le d\) and all radii are at least \(m^{-C}\), then \(T\le m^{C+9}\) for sufficiently large \(m\) depending on \(C,\epsilon\). When \(r=0\) use the constant density. For \(r>0\) put \(\rho_0=\min(1/2,\min_\gamma \rho_\gamma)\), \(q=\lceil4/\rho_0\rceil\) and
\[
 k_q(t)=\left|q^{-1}\sum_{j=0}^{q-1} e(jt)\right|^2,\qquad
 K(x)=\frac{\prod_{\gamma\in\Gamma} k_q(\gamma x/P)^s}
             {\mathbb E_y\prod_{\gamma\in\Gamma} k_q(\gamma y/P)^s}.
\]
One can take \(s=\lceil C_\epsilon r\log(2qr)\rceil\) for a sufficiently large constant. Outside \(D\), a failed coordinate has \(\|\gamma x/P\|>\rho_0\), and geometric summation gives \(k_q\le(2q\rho_0)^{-2}\le1/64\). The unnormalized product there is at most \(64^{-s}\). On the smaller Bohr set of common radius \(h=(100q\sqrt{rs})^{-1}\), the real part of the normalized geometric sum is at least \(1-2\pi^2q^2h^2\) in every coordinate. The product is at least \(1/2\), by Bernoulli's inequality. The denominator is consequently at least \(\frac12\lceil1/h\rceil^{-r}\). Since \(r\log\lceil1/h\rceil=O(r\log(2qr)+r\log C_\epsilon)\), the mass outside \(D\) is at most \(\epsilon\) with the stated choice of \(s\). The spectrum bound is \(T=r(q-1)s\), which proves the polynomial estimate. This argument uses only a fixed error \(\epsilon\).

In particular
\[
 \mu_{z+D}\ \le\ 2C_0^r\,h_z,\qquad
 h_z=\mu_{z+D_2}*K .                                                \tag{4}
\]
Indeed, for \(x\in z+D\) and \(y\in D\) one has \(x-y\in z+D_2\). The function \(h_z\) is a probability density, so \(|\widehat h_z|\le1\), and its spectrum lies in the same word set as \(K\). The exponential factor in (4) will be absorbed by an exponential tail.

## How much of the natural spectrum fits in short words?

Let \(\Gamma\) consist of \(r\) completely arbitrary frequencies, \(T\le m^J\) for some fixed \(J\), and
\[
 \mathcal V=\left\{w\in\{0,\pm1,\pm2\}^d:
       \gamma(w)\in\left\{\sum_{\gamma\in\Gamma} n_\gamma\gamma:
                                      \sum_\gamma |n_\gamma|\le T\right\}\right\}.
\]
The ordinary rational dimension \(\ell\) of the span of these **digit vectors** satisfies \(\ell\le C_J r\) for large \(m\). The bound concerns the vectors before mapping them into the cyclic group.

Choose \(\ell\) linearly independent vectors \(w_i\) from \(\mathcal V\) and one short-word representation of each image. Let \(U=\lfloor m^{1/4}\rfloor\), and sample the coefficients \(a_i\) independently and uniformly from \([-U,U]\cap\mathbb Z\). In one coordinate the sum \(\sum_i a_i w_{ij}\) has mean zero and summands of ranges at most \(4U\). Hoeffding's inequality gives probability at most
\[
                       2\exp[-b^2/(128\ell U^2)]
\]
of absolute value at least \(b/4\). The exponent grows at least as a positive constant times \(\sqrt m\), since \(\ell\le d=m^3\). With probability at least one half **every** coordinate lies strictly between \(-b/4\) and \(b/4\), by a union bound over \(d\) coordinates. The case \(\ell=0\) is immediate.

The resulting good coefficient tuples give distinct integer vectors by linear independence. Distinct good vectors also have distinct images in \(\mathbb Z/P\): the difference has coordinates of absolute value below \(b/2\), its integer radix sum has absolute value below \(P\), and successively reducing a zero radix sum modulo \(b\) forces all coordinates to vanish. Every image is a word in \(\Gamma\) with each coefficient of absolute value at most \(\ell UT\). Consequently
\[
                    (2U+1)^\ell/2\le(1+2\ell UT)^r.                 \tag{5}
\]
Taking logarithms, using \(\ell\le m^3\) and \(\log(2U+1)\ge(\log m)/4\), proves the dimension bound. For \(r=0\) digit separation gives \(\mathcal V=\{0\}\) directly.

Select \(\ell\) pivot coordinates on which projection is injective on the rational span. For \(0<\lambda\le1\), projecting can only reduce the number of nonzero coordinates. Hence
\[
                  \sum_{w\in\mathcal V}\lambda^{|\mathrm{supp}\,w|}
                           \le(1+4\lambda)^\ell.                    \tag{6}
\]

## The large values of the fixed correlation

For \(0<\lambda\le1/8\), \(|\phi|\le4\) and \(\log(1+y)\ge y-y^2\) for \(|y|\le1/2\) give the pointwise bound
\[
           \exp(\lambda\Psi)\le e^{16\lambda^2d}
                                      \prod_{j<d}(1+\lambda\phi_j).
\]
The Fourier coefficients of the product are the nonnegative weights \(\lambda^{|\mathrm{supp}\,w|}\) at \(\gamma(w)\). Integrating against (4), using (6) and \(|\widehat h_z|\le1\), yields, for \(r\le d\),
\[
 \Pr_{x\in z+D}(\Psi(x)\ge a d)
 \le 2\exp\!\left(r\log C_0+C_Jr\log(1+4\lambda)
                            -(\lambda a-16\lambda^2)d\right).        \tag{7}
\]
Here the integrand before applying (4) is positive; after taking Fourier coefficients, absolute values give the upper bound uniformly in the center \(z\).

If the average of \(H\) on \(z+D\) is at least \(1+\eta\), (2) and \(H\le e+o(1)\) imply that \(H\ge1+\eta/2\) on a proportion bounded below in terms of \(\eta\). At all those sites \(H_*\ge1+\eta/3\) for sufficiently large \(m\). The inequality \(\log H_*\le\tau\Psi\) implies \(\Psi\ge ad\) with \(a=4\log(1+\eta/3)>0\). Take \(\lambda=\min(1/8,a/32)\) in (7). Then \(\lambda a-16\lambda^2\ge\lambda a/2>0\), forcing \(r\ge c_{C,\eta}d\). Ranks above \(d\) already satisfy the assertion. Any additional positive probability convolution is an average of translates of \(H\), so the lower bound also applies after such smoothing.

For arbitrary smaller radii, a simpler estimate always gives \(r\log(2+1/\rho_0)\gg_\eta d\). Indeed, Haar integration of the same positive product selects just \(w=0\), so \(\Pr_{\rm Haar}(\Psi\ge ad)\le\exp(-c_\eta d)\). A set on which \(H\) has the required average must then have Haar mass \(O_\eta(e^{-c_\eta d})\). Apply the elementary Bohr volume lower bound above.

## A regular cut given by polynomial-length words

Suppose a Bohr set \(D\) is specified by \(k\le m^{C_1}\) frequencies, each a word of length at most \(m^{C_2}\) in a list of \(r\) generators. Suppose its radii are at least \(m^{-C_3}\). Assume the outer regularity estimate
\[
           |D_{1+t}|\le(1+100kt)|D| \qquad (0<t\le1/(100k))
\]
for the dilation multiplying all radii by \(1+t\). If any translate of \(D\) retains the fixed average \(1+\eta\), then \(r=\Omega_{C_1,C_2,C_3,\eta}(d)\), even when \(k\) is much larger than \(r\).

To see this, fix a small constant \(\epsilon>0\) depending on \(\eta\), and take \(t=\epsilon/(100k)\). Construct the preceding Fejér kernel on the **generator** frequencies at common radius \(t m^{-C_3-C_2}\), with exceptional mass \(\epsilon\). Every shift \(y\) in that generator Bohr set belongs to \(D_t\) by the triangle inequality on the circle. For such shifts, each translated cut \(D+y\) lies in \(D_{1+t}\) and has the same size as \(D\), so \(\|\mu_D(\cdot-y)-\mu_D\|_1\le2\epsilon\). Integration gives \(\|\mu_D*K-\mu_D\|_1\le4\epsilon\). The support of \(\widehat K\) lies in a word set in the \(r\) generators with polynomial budget in \(m\). By (2), smoothing changes the average of \(H_*\) by at most \(4e\epsilon\). Equations (5)–(6), now with \(\lambda=\tau\), bound the smoothed average on any translate by \((1+4\tau)^{C_Jr}\). Taking \(\epsilon\) sufficiently small gives \(1+\eta/2\le(1+1/d)^{C_Jr}\), proving the generator claim. Without outer regularity, (1) still applies directly to the number of frequencies actually defining the cut.

All the rank statements here are paper proofs. They apply to fixed sifted witnesses and give no upper bound for \(r_3(N)\).
