# A density increment from inhomogeneous coordinate spectra

**PROVED ON PAPER.** A progression deficit in an exact product of bounded coordinate weights gives a translated Bohr box of rank proportional to the relative entropy and radius bounded below by a constant. For a dependent input, the same conclusion follows if its coordinate marginals retain enough cubic Fourier mass. There is also an arbitrary-group version using a dissociated family and a radius of order the inverse square root of the rank. A family of actual progression-free sets shows why a deficit alone cannot guarantee such a family of frequencies.

All finite abelian groups carry uniform probability. Write \(f\ge0\), \(\mathbb E f=1\), \(L=\mathbb E f\log f\), \(\widehat f(\gamma)=\mathbb E f\bar\gamma\), and \(\Lambda(f)=\mathbb E_{x,t} f(x-t)f(x)f(x+t)\). For a set of density \(\alpha\), use \(f=1_A/\alpha\). Then \(L=\log(1/\alpha)\), and \(\mathbb E_{y\in B}f(x+y)\ge1+g\) says that the density of \(A\) on that translate is at least \((1+g)\alpha\). A rank counts the characters used. Radii here are in turns: \(B(\Gamma,\theta)=\{x:\|\arg\gamma(x)/(2\pi)\|_{\mathbb R/\mathbb Z}\le\theta\ (\gamma\in\Gamma)\}\).

## Exact products

**PROVED ON PAPER.** Let \(G=\prod_i G_i\) have odd order and \(f(x)=\prod_i f_i(x_i)\), where every \(f_i\) has mean one and \(0\le f_i\le M\) for fixed \(M>1\). If \(\Lambda(f)\le1-\delta\) with \(0<\delta\le1\), there is a set of at most
\[
 r=\left\lceil\frac{2M}{M-1}L\right\rceil
\]
coordinate characters such that at **each** radius \(1/12\le\theta\le1/6\) some translate has average at least \(\exp(\delta/[5(M-1)])\).

Indeed let \(V_i=\mathbb E(f_i-1)^2\), \(a_{i\gamma}=|\widehat f_i(\gamma)|\) for \(\gamma\ne1\), and \(h_i=\max_\gamma a_{i\gamma}\), using zero for a trivial factor. Fourier inversion gives \(\Lambda(f_i)=\sum_\gamma \widehat f_i(\gamma)^2\widehat f_i(\gamma^{-2})\). Thus \(|1-\Lambda(f_i)|\le h_i V_i\). By positivity and factorization, \(1-\prod_i\Lambda(f_i)\le\sum_i(1-\Lambda(f_i))_+\). Also \(V_i\le M-1\), and \(V_i\le2M\operatorname{Ent}(f_i)\) since \(x\log x-x+1\ge (x-1)^2/(2M)\) on \([0,M]\). Sorting by \(h_i\), the largest \(\lceil\sum V_i/(M-1)\rceil\) values have sum at least \(\delta/(M-1)\): with weights \(V_i/(M-1)\in[0,1]\), moving mass to the largest entries can only increase their weighted sum. Entropies add.

Choose one maximizing character from each retained nontrivial coordinate. Its Bohr arc has normalized coefficient at least \(\cos(2\pi\theta)\ge1/2\), by symmetry. If a real mean-zero function has a Fourier coefficient of modulus \(u\), its positive supremum is at least \(u/2\) by its \(L^1\) norm. Therefore some translate of the arc increases the average of \(f_i\) by at least \(h_i/4\). The translations combine coordinatewise. Multiply and use \(\log(1+x/4)\ge x/5\) for \(0\le x\le1\). For actual Cartesian sets the boundedness condition means that each one-coordinate set has density at least \(1/M\). The product set can have arbitrarily small density.

## Dependent sets on a product group

**PROVED ON PAPER.** Let \(f\) be any joint law relative to Haar, with marginals \(f_i\le M\), and define
\[
 U=\sum_i\sum_{\gamma\ne1}|\widehat f_i(\gamma)|^3.
\]
If \(U\ge\delta\), \(0<\delta\le1\), at most \(r=\lceil6L+\log(32M/(3\delta))\rceil\) coordinate characters suffice. At every radius above, some translate of the resulting box has average at least \(1+3\delta/(32M)\). The coordinates under \(f\) may have arbitrary dependence. An exact product of deficit \(\delta\) satisfies this hypothesis by the preceding product estimate with its individual Fourier terms retained: \(\sum a_\gamma^2 a_{\gamma^{-2}}\le\sum a_\gamma^3\) by Hölder and the permutation of frequencies in odd order.

For each nontrivial coordinate frequency choose a phase so its real part \(z_{i\gamma}(x_i)\) has mean \(a_{i\gamma}\) under \(f\). Independently for each \(i\), select at most one frequency, choosing \(\gamma\) with probability \(p_{i\gamma}=a_{i\gamma}^2/M\), and choosing none with the remaining probability. This is possible since \(V_i\le M-1\). For selected frequencies set
\[
 \Omega_S(x)=\prod_{(i,\gamma)\in S}(1+z_{i\gamma}(x_i)/4),\qquad
 Z_i(x_i)=\sum_\gamma p_{i\gamma}z_{i\gamma}(x_i).
\]
Then \(\mathbb E_S\Omega_S=\prod_i(1+Z_i/4)\), \(|Z_i|\le1\), and \(\mathbb E_f Z_i^2\le M\sum_\gamma p_{i\gamma}^2\) by Parseval applied to the complex sum before taking its real part. Using Jensen and \(\log(1+x)\ge x-x^2\) on \([-1/2,1/2]\), we get
\[
 \log\mathbb E_S\mathbb E_f\Omega_S
 \ge\sum_i\mathbb E_f(Z_i/4-Z_i^2/16)
 \ge 3U/(16M)
\]
since \(a^4\le a^3\). Put \(v=\sum_{i,\gamma}p_{i\gamma}\le2\sum_i\operatorname{Ent}(f_i)\le2L\); the last inequality is entropy subadditivity, equivalently positivity of the divergence from the product of marginals. The expected contribution of \(|S|>r\) is at most \(e^{-r}\mathbb E_S(5e/4)^{|S|}\le\exp(-r+3v)\). Subtraction leaves a realization of rank at most \(r\) with \(\mathbb E_f\Omega_S\ge1+3\delta/(32M)\).

Each selected factor is a positive mixture of normalized translates of its coordinate Bohr arc: if the normalized arc coefficient is \(c\ge1/2\), average translates with the probability density \(1+z_{i\gamma}/(4c)\). Multiplying these independent translation laws expresses \(\Omega_S\) as an average of normalized translates of the actual product box. One translate attains the claimed average. Since the frequencies are fixed before choosing the radius, one may also regularize the radius in that interval.

The marginal signal is stable under explicit perturbations: if a different joint law has corresponding marginal Fourier moduli \(b_{i\gamma}\), then the reverse triangle inequality gives \((\sum b^3)^{1/3}\ge U^{1/3}-(\sum |a-b|^3)^{1/3}\). Laws with identical marginals, including mixtures with identical marginals, have the same signal. The boundedness hypothesis concerns the marginals of the law receiving the increment. A genuine progression deficit of a dependent set can be invisible in those marginals. For instance \(A=\{(x,y)\in\mathbb F_3^2:x+y\ne0\}\) has both marginals uniform and normalized progression count \(3/4\).

## Dissociated characters in an arbitrary finite abelian group

**PROVED ON PAPER.** Suppose that a dissociated set \(D\) of characters satisfies \(\sum_{\gamma\in D}a_\gamma^3\ge\delta\), \(0<\delta\le1\), \(a_\gamma=|\widehat f(\gamma)|\). Dissociation means that a relation with exponents in \(\{-1,0,1\}\) must have all exponents zero. Without a marginal or supremum hypothesis, there is a nonempty subset \(S\subset D\) of size at most
\[
 r=\lceil12L+\log(32/(3\delta))\rceil
\]
such that on a translate of \(B(S,\theta)\) the average is at least \(1+3\delta/64\), at every \(0<\theta\le\sqrt{3\delta/(256\pi^2 r)}\).

Choose aligned real parts \(z_\gamma\) as above. Every product of factors \(1+c_\gamma z_\gamma\), \(0\le c_\gamma<1\), has Haar mean one by dissociation. Testing the entropy variational inequality against that product with \(c_\gamma=a_\gamma/2\) gives
\[
 L\ge\mathbb E_f\sum_\gamma\log(1+a_\gamma z_\gamma/2)
 \ge\tfrac14\sum_\gamma a_\gamma^2.
\]
Select each character independently with probability \(a_\gamma^2\). The previous Jensen calculation now uses \(\mathbb E_f (a_\gamma^2 z_\gamma)^2\le a_\gamma^4\), yielding a logarithmic gain \(3\delta/16\). Here \(v\le4L\); the same truncation leaves a nonempty \(S\) of rank at most \(r\), with \(\mathbb E_f\Omega_S\ge1+g\), \(g=3\delta/32\).

For \(H(u)=\log(1+\cos(u)/4)\), differentiation gives \(|H''(u)|\le5/9<1\). For \(y\in B(S,\theta)\), the mean of \(\log\Omega_S(x+y)\) and \(\log\Omega_S(x-y)\) is at least \(\log\Omega_S(x)-2\pi^2 r\theta^2\). Symmetry of the box and arithmetic-geometric means give \(\Omega_S*\mu_B\ge e^{-2\pi^2r\theta^2}\Omega_S\). The specified radius bounds the exponent by \(g/4\), so \(e^{-2\pi^2r\theta^2}(1+g)\ge(1-g/4)(1+g)\ge1+g/2\). Since \(\Omega_S\) has integral one, \(\langle f*\mu_B,\Omega_S\rangle\) gives an actual translated Bohr-set increment. This proof applies on prime cycles without treating the character phases as independent. It also applies to an integer set embedded in a prime cycle once the stated spectral witness is established. Localizing inside a prescribed parent Bohr set requires extra work.

## A progression-free family with no such spectral witness

**PROVED ON PAPER.** For each odd prime \(q\), choose a quadratic nonresidue \(\nu\) and put \(A=\{(x,y,x^2-\nu y^2):x,y\in\mathbb F_q\}\). It has density \(1/q\). A progression in its graph forces the quadratic form of the step in the first two coordinates to vanish, hence forces both coordinates of that step to be zero. Consequently \(\Lambda(\mu_A)=1/q\), since only the \(q^2\) diagonal progressions remain. Every nontrivial Fourier coefficient of \(\mu_A\) has magnitude zero or \(1/q\). When the last frequency is zero this follows by linear orthogonality. Otherwise, square the modulus of the sum over \((x,y)\), change to a base point and displacement, and sum over the base point. The polar form is nonsingular, so only zero displacement survives, giving squared modulus \(q^2\) before division by \(q^4\).

Distinct subsets of a dissociated family have different sums. Thus even the largest cubic signal over all such families is at most \(3\log_2(q)/q^3\), which tends to zero. The progression deficit tends to one. The obstruction is to recovering a dissociated cubic witness from an arbitrary deficit. It leaves open other ways to find a density increment.

**COMPUTED.** The standard-library checker counts the actual progressions in finite examples, evaluates all correlations in the quadratic graph to certify the Fourier magnitudes without floating-point trigonometry, and enumerates the randomized selectors for a dependent weight. [Exact checks](../work/phase18_inhomogeneous_increment.py) · [Transcript](../work/phase18_inhomogeneous_increment.log)

Entropy bounds for dissociated characters and the use of positive Riesz products have established antecedents. The argument above gives its constants and proof without a priority claim. [Sanders, §6](https://msp.org/apde/2012/5-3/apde-v5-n3-p05-s.pdf) · [Raghavan, current upper-bound framework](https://arxiv.org/abs/2603.27045)
