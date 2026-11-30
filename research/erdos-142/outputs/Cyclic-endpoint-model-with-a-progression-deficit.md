# A global cyclic model for sifted endpoint sets

**PROVED ON PAPER.** Let \(m\) be a positive integer tending to infinity, and put \(d=m^3\). The construction below works on either of these cyclic groups:

* \(\mathbb Z/M\), where \(M=\prod_{j=0}^{d-1}p_j\) for distinct primes \(p_j\ge11\);
* \(\mathbb Z/P\), for any prime \(P>b_m^{d+1}\), with \(b_m=100m^2\).

Let \(V\) denote the chosen group, \(N=|V|\), and use Haar probability throughout. There are sets \(A,B\subseteq V\) of densities \(\alpha,\beta\), with
\[
 L=\log(2/\alpha)=100m+O(1),\qquad
 \log(1/\beta)=25m^2+o(1),
\]
having the following properties. Write \(\mu_A=1_A/\alpha\), \(R_f(t)=\mathbb E_x f(x)f(x+t)\), \(R_A=R_{\mu_A}\), and define \(R_B\) analogously.

1. The normalized progression count \(\mathbb E_{x,t}\mu_A(x-t)\mu_A(x)\mu_A(x+t)\) is at most \(e^{-2}+o(1)<1/2\), including the diagonal.
2. \(\|R_A\|_m>9/8\) for all sufficiently large \(m\). For \(\sigma=2\) and \(S_\sigma=\{R_A\ge(127/128)\sigma\}\), using the two equal endpoint sets \(A_1=A_2=B\) gives
   \[
   \langle1_{S_\sigma},R_B\rangle=1-o(1),\qquad
   \langle R_A,R_B\rangle=e+o(1)<2\sigma .
   \]
   In particular the endpoint density is \(\alpha^{O(m+L)}\).
3. There is an explicit real score \(\Psi\) below such that \(\log R_A(t)=m^{-2}\Psi(t)+o(1)\) uniformly off zero. For each fixed \(C\ge9/8\), the Haar density of \(S_{\sigma'}\) is at least \(\exp[-O_C(m)]\), uniformly for \(9/8\le\sigma'\le C\).

These are the global norm, success and endpoint energy conditions used in Raghavan's Lemma 3.3, realized here in an odd cyclic group. That lemma asks for endpoint sets in the ambient group. Our rounding samples \(B\) separately from \(A\). The population has an actual progression deficit, while the local Bohr-pair conclusions in the integer argument have additional hypotheses. This model supplies no new upper or lower bound on \(r_3(N)\). [Raghavan, Sections 3 and 4](https://arxiv.org/html/2603.27045v3#S3)

## Frequencies and exact low-degree integration

Let \(\mathbb T=\mathbb R/\mathbb Z\), \(\mathrm e(u)=e^{2\pi i u}\), and set
\[
 \phi(u)=\sum_{k\in\{-2,-1,1,2\}}\mathrm e(ku),\quad
 \phi_j(x)=\phi(\theta_j(x)),\quad \Psi(x)=\sum_{j=0}^{d-1}\phi_j(x).
\]
In the squarefree case use \(\theta_j(x)=x/p_j\bmod1\); in the prime case use \(\theta_j(x)=b_m^j x/P\bmod1\). In either case the average of **any** trigonometric polynomial in \(\theta_0,\ldots,\theta_{d-1}\) of degree at most 8 in each coordinate equals its integral on \(\mathbb T^d\). In the squarefree case the Chinese remainder theorem makes the residue coordinates independent, and no nonzero frequency of absolute value at most 8 vanishes on a group of order \(p_j\). In the prime case, if \(|k_j|\le8\), the integer \(\sum k_j b_m^j\) has absolute value less than \(P\) and vanishes only for the all-zero tuple, by reduction modulo \(b_m\) followed by induction. Character orthogonality proves the integration identity. It holds for every fixed translate and separately in each independent group variable. This identity concerns low-degree tests; no independence of the \(\theta_j\) on a prime cyclic group is presumed.

Let \(s=1/m,\ v=1/(2\sqrt m)\), and put
\[
 F(x)=\prod_j(1-s\phi_j(x)),\qquad G(x)=\prod_j(1+v\phi_j(x)).
\]
For large \(m\) these are positive probability densities. On one circle the character averages yield
\(\mathbb E\phi=0,\ \mathbb E\phi^2=4,\ \mathbb E\phi^3=6\). Indeed the last count comes from the permutations of \(1,1,-2\) and their negatives. Distinct endpoint modes \(\xi=\pm1\) have \(-2\xi\) in the same four-element frequency set, and \(\xi=\pm2\) do not. Thus the one-coordinate progression count of \(1-s\phi\) is \(1-2s^3\), by the identity \(\sum_\xi\widehat f(\xi)^2\widehat f(-2\xi)\). Integrating in the two independent progression variables gives the count of \(F\) as \((1-2s^3)^d\to e^{-2}\). In each variable the degrees used are at most 6 in each coordinate.

On both groups the exact difference correlations are
\[
 R_F(t)=\prod_j(1+s^2\phi_j(t)),\quad R_G(t)=\prod_j(1+v^2\phi_j(t)).
\]
Hence \(\log R_F(t)=s^2\Psi(t)+O(ds^4)=s^2\Psi(t)+O(1/m)\) uniformly. Under the difference law of density \(R_G\), the first and second moments of \(R_F\) are \(Z^d,Z_2^d\), where
\[
 Z=1+4s^2v^2,\qquad Z_2=1+8s^2v^2+4s^4+6s^4v^2 .
\]
These integrands have coordinate degree at most 6. Since \(Z^d\to e\), \(Z_2/Z^2=1+O(s^4)\) and \(ds^4\to0\), we have \(R_F\to e\) in probability under \(R_G\). Both the success level and the energy are thereby constant in \(m\).

## Uniform truncation without independence on a prime cycle

For \(u=-s\) or \(u=v\), write \(J_u=\prod(1+u\phi_j)\) and
\[
 J'_u=J_u1_{\{\log J_u\le50du^2\}}.
\]
We show \(R_{J'_u}(t)=(1-o(1))R_{J_u}(t)\) **uniformly in \(t\)**, for both signs. Fix \(t\) and weight \(z\) by \(J_u(z)J_u(z+t)/R_{J_u}(t)\). The mean and second moment of \(u\Psi(z)\) under this law agree exactly with those under the corresponding product measure on \(\mathbb T^d\): insertion of \(\Psi\) or \(\Psi^2\) raises the degree in any coordinate from at most 4 to at most 8. The same assertion holds with \(z+t\) in place of \(z\).

On one coordinate the product-model marginal is
\((1+u\phi(x))(1+u\phi(x+\theta_j(t)))/(1+u^2\phi(\theta_j(t)))\), or its translate. Since \(|\phi|\le4\), it differs from 1 by at most \((8|u|+20u^2)/(1-4u^2)\le9|u|\) for large \(m\). The mean of \(u\phi\) is therefore at most \(36u^2\), and the variance is at most \(16u^2\). Independence in the **comparison product measure** and exact moment transfer give mean at most \(36du^2\) and variance at most \(16du^2\) for \(u\Psi\) under the cyclic two-site law. Since \(\log J_u\le u\Psi\), Chebyshev bounds the probability of losing either endpoint by \(32/(14^2du^2)=o(1)\). This proves the uniform claim. Integrating correlations shows \(\mathbb E J'_u=1-o(1)\). Write \(F'=J'_{-s},G'=J'_v\).

## Rounding and all bounded levels

Independently at each group element include it in \(A\) with probability \(aF'\), \(a=e^{-100ds^2}\), and in \(B\) with probability \(bG'\), \(b=e^{-100dv^2}\). The truncations make the probabilities at most one. Changing one Bernoulli variable alters a density by at most \(1/N\), an unnormalized difference correlation by at most \(2/N\), and the raw three-term progression average by at most \(3/N\). With tolerance \(N^{-1/4}\), the bounded-differences bound per test is at most \(2e^{-2\sqrt N/9}\). A union bound over the \(O(N)\) tests gives one realization satisfying all those deviations from their expectations.

The actual densities are \(\alpha=a(1+o(1)),\ \beta=b(1+o(1))\). For \(t\ne0\), the expected unnormalized correlations are \(a^2R_{F'}(t)\) and \(b^2R_{G'}(t)\) by independence of the two sites. The rounding errors divided by \(a^2,b^2\) are \(\exp[-\Omega(d)]\), since \(N\ge11^d\). They are small even relative to the minimum weighted correlations: the minima of \(R_F,R_G\) are at least \((1-4s^2)^d=\exp[-O(m)]\) and \((1-4v^2)^d=\exp[-O(m^2)]\), respectively. Uniform truncation therefore gives
\[
 R_A(t)=(1+o(1))R_F(t),\qquad R_B(t)=(1+o(1))R_G(t)\qquad(t\ne0).
\]
In the energy the exceptional zero contributes \(1/(N\alpha\beta)=o(1)\); the weighted zero likewise contributes at most \(N^{-1}\exp[O(m^2)]\). These estimates prove the energy and transfer success from \(R_G\) to \(R_B\). For the progression count, the three sites are distinct at each nonzero step. The expected raw count is at most \(a^3\Lambda(F')+a/N\le a^3\Lambda(F)+a/N\). Dividing by \(\alpha^3\) and using the rounding tolerance gives the stated deficit. The expression with \(\mu_{-2\cdot A}\) in the printed Lemma 3.2 also has the same upper bound: the weighted count agrees because \(F'\) is even, and the signed equation \(x+y=-2z\) has at most \(3N\) ordered pairs involving repeated sites. Include its raw average in the same bounded-differences check.

For an explicit input moment, \(R_A>5/2\) with probability \(1-o(1)\) under \(R_G\). By Cauchy–Schwarz and \(\mathbb E R_G^2=(1+4v^4)^d\le e^{m/4}\), this event has Haar probability at least \((1-o(1))e^{-m/4}\). Hence \(\|R_A\|_m\ge(5/2)e^{-1/4}(1-o(1))>9/8\).

Finally fix any \(C\ge9/8\) and let \(D=1+\max(0,\log C)\). Use the explicit probability tilt
\[
 Q_D(x)=\prod_j(1+u\phi_j(x)),\qquad u=D/(4m).
\]
For large \(m\) it is positive. Under \(Q_D\), the score \(s^2\Psi\) has exact mean \(4dus^2=D\) and variance at most \(16ds^4=16/m\), by bounded-degree integration. Therefore \(R_A(t)\ge C\) with probability \(1-o(1)\) under this law, including the harmless point \(t=0\) where \(R_A(0)=1/\alpha\). Its squared \(L^2\) norm is \((1+4u^2)^d\le e^{D^2m/4}\). Cauchy–Schwarz gives the uniform bound
\[
 |S_{\sigma'}|/N\ \ge\ (1-o(1))e^{-D^2m/4}\qquad(9/8\le\sigma'\le C).
\]

For the prime-order examples one may choose \(b_m^{d+1}<P<2b_m^{d+1}\) by Bertrand's postulate. Then \(\log P=O(m^3\log m)\). If a global almost-period set is wanted, \(X=\{0\}\) produces zero approximation error and has density above the \(\exp[-O(L^4)]\) scale. No interval localization is used.

**COMPUTED.** The rational Fourier checker verifies individual primes, composite cyclic groups with two and three active prime factors, and two separated frequencies on a single prime cycle. It computes the two three-variable counts, the correlation moments, the tilt energy and frequency separation directly. The truncation, simultaneous rounding and limiting claims are proved on paper. [Exact checker](../work/phase18_crt_endpoint_model.py)
