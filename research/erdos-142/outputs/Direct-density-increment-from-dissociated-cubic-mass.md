# A direct density increment from dissociated Fourier contributions

**PROVED ON PAPER.** Let \(G\) be a finite abelian group of odd order, \(A\subseteq G\) nonempty, \(\alpha=|A|/|G|\), \(L=\log(2/\alpha)\) and \(f=1_A/\alpha\). Use Haar probability. Write \(a_\gamma=|\widehat f(\gamma)|\), where \(\widehat f(\gamma)=\mathbb E_x f(x)\overline{\gamma(x)}\). The zero character is trivial, and \(2\gamma\) means the square of the character. A family is dissociated if its only zero character sum with coefficients in \(\{-1,0,1\}\) has all coefficients zero.

Suppose a dissociated family \(\Gamma\) satisfies, for \(0<\delta\le1\),
\[
 \sum_{\gamma\in\Gamma}a_\gamma^2a_{2\gamma}\ge\delta .
\]
There is a regular Bohr set of rank \(O(L/\delta)\) and radius at least \(c\delta/L\) on some translate of which \(A\) has relative density at least \((1+c\delta)\alpha\), for an absolute \(c>0\). No factorization of \(f\) or common phase for its Fourier coefficients is assumed.

For its connection with progressions, if \(\Lambda(f)=\mathbb E_{x,d}f(x-d)f(x)f(x+d)\), Fourier expansion gives \(\Lambda(f)=\sum_\gamma\widehat f(\gamma)^2\widehat f(-2\gamma)\). Thus negative real contributions from \(\Gamma\) totaling \(\delta\) in magnitude suffice. A deficit \(1-\Lambda(f)\) by itself need not concentrate on such a family, as shown below.

## A product averaged over distinct frequencies

**PROVED ON PAPER.** For each nonzero character \(i\), choose \(|z_i|=1\) so that \(\mathbb E_f\Re(z_i i(x))=a_i\), where \(\mathbb E_f h=\mathbb E(fh)\). For any dissociated family \(I\), put \(S=\sum_I a_i^2\), \(T=\sum_I a_i^3\). First \(S\le4L\): the nonnegative product
\[
 D(x)=\prod_{i\in I}(1+(a_i/2)\Re(z_i i(x)))
\]
has Haar mean one by dissociation. Thus \(\mathbb E_f\log D\le\log\mathbb E_fD\le\log(1/\alpha)\). Each factor contributes at least \(a_i^2/4\) to the first quantity, since \(\log(1+y)\ge y-y^2\) for \(|y|\le1/2\). This proves the needed form of Chang's entropy estimate. The use of dissociation and positive trigonometric products in large-spectrum estimates is classical. [Lee, *Covering the large spectrum and generalized Riesz products*](https://doi.org/10.1137/15M1048604)

Assume \(T>0\) and \(\max_{I}a_i\le T/1000\). Draw \(k=\lceil S/T\rceil\) independent indices with probabilities \(p_i=a_i^2/S\). Define \(h_i(x)=1+\Re(z_i i(x))/2\in[1/2,3/2]\) and \(M(x)=\sum p_i h_i(x)\). For each fixed \(x\), weighting tuples by \(\prod_jh_{i_j}(x)\) changes each individual law to \(p'_i=p_i h_i(x)/M(x)\le3p_i\). The total weight of distinct tuples, before renormalizing, is therefore at least
\[
 M(x)^k\left(1-9\binom{k}{2}\sum_i p_i^2\right).
\]
Since \(T\le S\) and \(k\le2S/T\), the fraction lost is at most \(18\sum a_i^4/T^2\le18/1000\). Also \(\mathbb E_f M=1+T/(2S)\). Jensen and Bernoulli's inequality give \(\mathbb E_f M^k\ge1+kT/(2S)\ge3/2\). It follows that some distinct tuple has product \(D_I=\prod_{j=1}^k h_{i_j}\) with \(\mathbb E_f D_I\ge(1-18/1000)(3/2)>7/5\). Its Haar mean is one, again by dissociation.

Take a regular radius in \([1/(20k),1/(10k)]\) for the Bohr set \(B\) on these \(k\) frequencies, using the usual regularization lemma. For \(t\in B\), the \(j\)-th factor at \(x+t\) is at least \((1-1/(10k))h_{i_j}(x)\), since its absolute change is at most \(1/(20k)\) and \(h_{i_j}\ge1/2\). Thus \(D_I(x+t)\ge(9/10)D_I(x)\). Averaging and moving convolution across the inner product gives \(\mathbb E[(f*\mu_B)D_I]\ge(9/10)(7/5)>5/4\), where \(\mu_B=1_B/|B|_{\rm Haar}\). A translate of \(B\) has density at least \(5\alpha/4\). [Bohr regularization, Raghavan, Lemma A.3](https://arxiv.org/html/2603.27045v3#A1)

To finish the theorem use \(a^2b\le(2a^3+b^3)/3\). One of \(\Gamma,2\Gamma\) has \(T\ge\delta\), and doubling is an automorphism, preserving dissociation. Either the preceding argument applies in rank at most \(2S/T\le8L/\delta\), or some \(a_i>T/1000\ge\delta/1000\). In this last case use just \(i\) at a regular radius in \([1/8,1/4]\). For \(g=f*\mu_B\), \(|\widehat g(i)|\ge(3/4)a_i\), since \(|1-i(t)|\le1/4\) on \(B\). As \(\mathbb E g=1,\ \|g-1\|_1\ge|\widehat g(i)|\) and \(\|g-1\|_1\le2(\|g\|_\infty-1)\), the multiplicative increment is at least \(1+3\delta/8000\).

## A fractional cover by dissociated families

**PROVED ON PAPER.** Suppose the cubic mass condition instead holds on a set \(E\) of nontrivial characters. Suppose dissociated subfamilies have nonnegative weights with total \(K\ge1\), and each frequency in \(E\) is covered with weight at least one. The same density gain \(1+\Omega(\delta)\) holds with rank \(O((K^2+KL)/\delta)\) and radius at least \(c\delta/(KL)\).

Put \(U=E\cup2E\). Young's inequality gives \(\sum_Ua_i^3\ge\delta\), since doubling is injective. The original cover and its double cover \(U\) with total weight at most \(2K\). Set \(\tau=\delta/(10000K)\). If the frequencies \(a_i\ge\tau\) in \(U\) carry cubic mass at least \(\delta/2\), then their square energy is at least \(\delta/2\). Choosing them up to the first time this square energy reaches \(\delta/2\) takes at most \(\lceil\delta/(2\tau^2)\rceil\) frequencies. For a regular Bohr set on them at radius between \(1/8\) and \(1/4\), Parseval gives \(\|f*\mu_B\|_2^2\ge1+(3/4)^2\delta/2\). Since this convolution is nonnegative of mean one, its supremum is at least its squared \(L^2\) norm.

Otherwise the small frequencies carry at least \(\delta/2\) cubic mass, and some dissociated member of the weighted cover, restricted to them, has \(T\ge\delta/(4K)\). Its maximum amplitude is at most \(T/2500\). The distinct-tuple argument gives a \(5/4\) density factor in rank at most \(32KL/\delta\), at radius at least \(c\delta/(KL)\). For fixed \(\delta\), \(K=O(L^{3/2})\) suffices to obtain rank \(O(L^3)\). This is a global finite-group result. A local Bohr-set iteration would need a further argument for its local densities and boundary errors.

## A progression-free set with dispersed cubic contributions

**PROVED ON PAPER.** Fix \(q=3^m\) and take a nonsquare \(\nu\in\mathbb F_q^\times\). View \(G=\mathbb F_q^3\) as the additive group \(\mathbb F_3^{3m}\). The set
\[
 A=\{(x,y,x^2-\nu y^2):x,y\in\mathbb F_q\}
\]
has density \(1/q\) and has no nonconstant three-term progression: the midpoint condition forces the projected step \((u,v)\) to satisfy \(u^2-\nu v^2=0\), hence \(u=v=0\). Its normalized progression count is \(1/(|G|\alpha^2)=1/q\).

Every nontrivial Fourier amplitude \(a_\gamma\) is at most \(1/q\). Indeed write a character as \(\psi(rx+sy+tz)\) for a fixed nontrivial additive character \(\psi\) of \(\mathbb F_q\). When \(t=0\) nontriviality gives amplitude zero. For \(t\ne0\), completing the two squares reduces the unnormalized Fourier sum to two quadratic Gauss sums, each of absolute value \(\sqrt q\). For any \(c\ne0\), squaring the absolute value of \(\sum_x\psi(cx^2)\) and substituting \((u,v)=(x-y,x+y)\) gives \(\sum_{u,v}\psi(cuv)=q\). Divide their product by \(|A|=q^2\).

All subset sums of a dissociated family are distinct; hence every such family has size at most \(\log_2|G|=3\log_2q\). A set with a fractional dissociated cover of weight \(K\) thus carries absolute cubic mass at most \(3K\log_2(q)/q^3\). In particular no fixed polynomial \(K=O(L^c)\) can account for a fixed positive part of the deficit as \(m\to\infty\). Yet the line \(\{(u,0,u):u\in\mathbb F_q\}\), a subspace of codimension \(2m\) over \(\mathbb F_3\), meets the graph in exactly two points \(u=0,1\). Its density is \(2\alpha\). This example separates the sufficient spectral hypothesis from the existence of a direct increment.

**COMPUTED.** The independent checker exhausts the graph over \(\mathbb F_9\), including its progression count, every Fourier coefficient and the secant-line intersection. It also expands all sampled tuples on a separate non-product set, checking the distinct-tuple reweighting identity with rational arithmetic. [Exact checker](../work/phase18_dissociated_increment.py)
