# An obstruction for all endpoint pairs, and what avoids it

**PROVED ON PAPER.** On a family of actual subsets of \(\mathbb F_3^{m^3}\), the proposed enlargement of a sifted endpoint relative to the **full** high-correlation set fails for every eligible choice of endpoints and level. The same sets also admit a cheap density increment. Both statements concern the finite-field model of the upper-bound argument. The log exponent for integer progression-free sets is open. [Model construction and its verification](Cubic-rank-for-a-fixed-sifted-correlation.md) · [Raghavan, Lemma 3.3 and Theorem 3.4](https://arxiv.org/html/2603.27045v3#S3)

Let \(A\) be the family from the linked construction, \(G=\mathbb F_3^d,\ d=m^3,\ M=3^d\). Write \(L=\log(2/\alpha)=20m+O(1)\), where \(\alpha=|A|/M\). For \(\sigma\ge9/8\), let \(S_\sigma=\{t:R_A(t)\ge(127/128)\sigma\}\). Say that a pair succeeds when \(x-y\in S_\sigma\) with probability at least \(9/10\) for independent uniform endpoints in the specified sets. This probability is weaker than the requirement \(127/128\).

For **each** fixed \(C>0\), for all sufficiently large \(m\), the following holds.

* Whenever two endpoints of densities at least \(e^{-Cm^2}\) succeed, the level is bounded: \(\log\sigma=O_C(1)\).
* Fix either endpoint \(E\) of density at least \(e^{-Cm^2}\). **Any** set \(K\) which succeeds against \(E\) has density at most \(e^{-c_Cm^2}\). This includes the enlarged set of all \(x\) whose conditional success against \(E\) is at least \(1-2/128\).
* If the level was attained by such a pair, \(|S_\sigma|/M\ge e^{-O_C(m)}\). Thus \(\log(|S_\sigma|/|K|)\ge c'_C m^2\) for every nonempty successful enlargement. At these levels \(L\log\sigma=O_C(m)\). Repeating the second part in the opposite direction shows that both original log inverse endpoint densities are \(\Theta_C(m^2)\). Their product costs \(\Theta_C(L^4)\). Applying even stricter success and energy tests cannot undo this lower bound.

The sets satisfy the input moment with \(p=m\) and normalized progression mass below \(1/2\); a successful pair satisfying both sifting energy bounds exists. Every fixed implicit constant in the published density floors with \(p=O(L)\) is covered by choosing \(C\) large enough. The statement bounds the cost measured by these two endpoint density parameters. It does not give a lower bound on the rank of every density increment.

## A bound on all independent endpoints

Write \(\chi=(2,-1,-1)\) and \(T(t)=\sum_{i=1}^d\chi(t_i)\). The construction gives, uniformly for \(t\ne0\),
\[
 \log R_A(t)=T(t)/m^2+o(1).
\]
It also gives \(|S_\sigma|/M\ge\exp[-O_H(m)]\) for \(9/8\le\sigma\le H\), for any finite \(H\). This follows by taking the single binomial level with \(T\) just above \((1+\log((127/128)H))m^2\). [Uniform shift estimate and binomial calculation](Cubic-rank-for-a-fixed-sifted-correlation.md)

For sets \(K,E\) of log inverse densities \(k,e\), their normalized indicators are \(\mu_K,\mu_E\). Define \(T_u h=(1-u)\mathbb Eh+uh\) on one ternary coordinate and tensor it on the group. For \(0\le u\le1/\sqrt6\),
\[
 \|T_u^{\otimes d}\mu_K\|_2\le \exp(6u^2 k).
\]
Indeed on one coordinate normalize a nonnegative \(h\) to mean one; then \(h\le3\), and \(\operatorname{Ent}(h)=\mathbb E h\log h\ge\operatorname{Var}(h)/6\) by the second derivative of \(x\log x-x+1\). With \(p=1+6u^2\le2\), Jensen under the law \(h\) gives \(\log\|h\|_p\ge(p-1)\operatorname{Ent}(h)/p\ge u^2\operatorname{Var}(h)/2\). This dominates \(\log\|T_u h\|_2=\frac12\log(1+u^2\operatorname{Var}(h))\). The bound tensorizes by applying each one-coordinate inequality and moving its \(L^p\) norm through an \(L^2\) norm by Minkowski. Finally \(\|\mu_K\|_p=\exp((1-1/p)k)\).

Exponentially tilting the uniform displacement by \(e^{\lambda T(t)}\) gives exactly the ternary noise kernel with parameter
\[
 \rho(\lambda)=\frac{e^{3\lambda}-1}{e^{3\lambda}+2}\le (9/8)\lambda,\qquad \lambda\ge0 .
\]
The upper bound follows by maximizing the derivative. Hoeffding's one-coordinate exponential bound gives \(\log \mathbb E_{\rm Haar}e^{\lambda T}\le9d\lambda^2/8\), since \(\chi\) has mean zero and range length three. As \(T_\rho=T_uT_v\) for \(uv=\rho\), Cauchy–Schwarz gives the following for independent \(x\in K,y\in E\) and \(u,v\le1/\sqrt6\):
\[
 \Pr[T(x-y)\ge t]\le
 \exp\!\left(-\lambda t+\tfrac98 d\lambda^2+6u^2k+6v^2e\right). \tag{1}
\]
The contribution of \(x=y\) to the success event is at most \(1/|E|\le e^{Cm^2}/3^{m^3}=o(1)\). On every other successful difference \(t\), \(T(t)\ge m^2(\log((127/128)\sigma)-o(1))\).

For the first conclusion put \(k,e\le Cm^2,\ \lambda=1/m,\ u=v=\sqrt\rho\) in (1). Success at probability \(9/10\) forces \(\log((127/128)\sigma)\le9/8+(27/2)C+o(1)\).

For the second conclusion fix \(a=\tfrac12\log((127/128)(9/8))>0\). A nonzero successful difference has \(T\ge a m^2\) for large \(m\). Choose \(\lambda=\delta/m\) with \((9/8)\delta<a/4\), and put \(u^2=P\rho,\ v^2=\rho/P\). Fix \(P\ge1\) so large that \((27/4)C/P<a/4\); then fix \(c_C>0\) so small that \((27/4)Pc_C<a/4\). For large \(m\) both noise parameters are permitted. If \(e\le Cm^2\) and \(k\le c_Cm^2\), the right-hand side of (1) is at most \(e^{-a\delta m/4}\). This contradicts success. The two claims and the uniform bound for \(S_\sigma\) give the asserted obstruction.

## The same set supplies two ways around the obstruction

**PROVED ON PAPER.** The full level \(S_\sigma\) can be replaced by a much smaller subset that still receives almost all differences of a suitably chosen pair. At \(\sigma=3/2\), let \(W\) be the subgroup that sets \(r=\lfloor m^2/4\rfloor\) specified coordinates to zero. In the product model of the construction, with \(s=1/m\), the mean of \(R_F\) on \(W\) is \((1+2s^2)^r\to\sqrt e\), where \(e\) here is Euler's number. Its variance divided by its squared mean is \((1+2s^4)^{d-r}-1=o(1)\). The actual \(R_A\) agrees multiplicatively with \(R_F\) uniformly off zero; the exceptional point contributes at most \(1/(\alpha |W|)=o(1)\) to the average. Thus \(S'=S_{3/2}\cap W\) fills \(1-o(1)\) of \(W\). Use \(S'\) and \(W\) as the two endpoint sets, and \(S'\) as the permitted set of differences. The difference with an independent uniform element of \(W\) is uniform on \(W\), so success tends to one. The energy for \(W\) tends to \(\sqrt e\); the energy of \(S'\) is at most \((|W|/|S'|)^2\) times that for \(W\). Both are below \(3\). The size ratio between this permitted support of differences and the first endpoint is exactly one, and the other log inverse density is \(O(m^2)\). This gives an actual choice satisfying the global estimates with the restricted support. It explains why replacing the full superlevel set must be considered explicitly.

**PROVED ON PAPER.** There is also a direct density increase of \(e^{1/4}-o(1)\) **as a multiplicative factor** on a translate of codimension \(\lceil m/4\rceil=O(L)\). Fix this many coordinates to residue 1. In the product model the relative density multiplier on this fiber is \((1+1/m)^{\lceil m/4\rceil}\). Under the resulting tilted law the fixed log weight is \(O(1)\); the remaining log weights have sum of means at most \(8m\) and their concentration width is \(O(\sqrt m)\), as in the linked proof. The cutoff at \(10m\) loses a proportion \(o(1)\) of the fiber's weighted mass. In the Bernoulli rounding, include its relative density as one further observable: for the raw average over \(G\) of the indicator times the fiber indicator, changing a site costs at most \(1/M\). The simultaneous tolerance \(M^{-1/4}\) is \(o(e^{-20m}3^{-\lceil m/4\rceil})\). Thus a realization satisfying all the previous conditions has this density increase as well.

**COMPUTED.** The script separately verifies the noise identity on a finite group and the mean/variance calculation for the restricted support, with rational inequalities at a sample scale. These checks support identities in the argument. The quantification over every endpoint pair and every large \(m\) comes from (1). [Exact referee](../work/phase18_all_endpoint_sifts.py)

**IDEA.** Test the least size of a subset \(S'\subseteq S_\sigma\) carrying the required fraction of the actual differences, jointly with the two endpoint energies, or seek a direct increment before the global sifting step. This example rules out the universal full-level enlargement estimate in the global ternary model but satisfies both alternatives. Whether either alternative saves a logarithmic power in the integer iteration is open.

