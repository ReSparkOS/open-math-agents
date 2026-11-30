# Matching ranks for a direct increment and a sifted correlation in one cyclic cap

**PROVED ON PAPER.** On a sequence of odd cyclic groups there are progression-free sets \(A\) for which finding a fixed density gain on a regular Bohr set takes order \(m\) frequencies. Preserving a fixed gain in a specified sifted correlation of the same \(A\) takes order \(m^3\). The lower bounds allow arbitrary frequencies mixing the two coordinates of a cyclic Chinese-remainder representation. Both upper bounds hold at a positive constant radius. The largest individual Fourier bias of the normalized original set is \((1+o(1))/m\).

## Parameters and statement

Let \(m\to\infty\) through the integers. Set \(d=m^3,\ b=100m^2\), and choose a prime \(b^{d+1}<P<2b^{d+1}\). Choose a power of two \(q\) with \(\log q=m(\log m)^2+O(1)\). Put \(Q=q^2+q+1,\ h=q+1,\ Y=\mathbb Z/Q\) and \(G=\mathbb F_P\times Y\). For large \(m\), \(Q<P\), so \(G\) is cyclic of order \(N=PQ\). Use Haar probability, \(\mu_A=1_A/\alpha\), \(\alpha=|A|/N\), and \(R_A(t)=\mathbb E_x\mu_A(x)\mu_A(x+t)\).

There exist \(A,B\subset G\) with the following simultaneous properties.

* \(A\) has no nonconstant cyclic three-term progression and \(L=\log(2/\alpha)=\Theta(\sqrt{\log N})=\Theta(m^{3/2}\sqrt{\log m})\). The equal sifted endpoints \(B,B\) have \(\log(1/\beta)=25m^2+o(1)\). At threshold \(2\), the \(R_B\)-probability that \(R_A\ge(127/128)2\) tends to one, \((R_A*R_B)(0)\to e\), and \(\|R_A\|_m>9/8\).
* Fix \(C>0\) and \(0<\eta<e^{1/8}-1\). Among translates of regular Bohr sets with all angular radii at least \(m^{-C}\), the minimum rank giving relative density of \(A\) at least \(1+\eta\) is \(\Theta_{C,\eta}(m)\).
* For every fixed \(C>0\) and \(0<\eta<e-1\), the minimum rank of a translated Bohr set of radii at least \(m^{-C}\) giving average \(H=R_A*R_B\) at least \(1+\eta\) is \(\Theta_{C,\eta}(m^3)\). This lower bound also holds for irregular sets and after further convolution of \(H\) with a probability density.

Here “relative density \(1+\eta\)” means average of \(\mu_A\) at least \(1+\eta\). Radii measure phase distance in turns. The direct lower bound only needs the outer regularity estimate \(|D_{1+t}|\le(1+100rt)|D|\) for \(0<t\le1/(100r)\), where all radii of a rank-\(r\) box are multiplied by \(1+t\). The usual chord-regular boxes of a common radius satisfy the needed angular outer estimate by concavity of \(2\sin(\pi\rho)\) for \(0\le\rho\le1/2\). The same sequence of examples works for every fixed \(C,\eta\) in these ranges.

## Base sets and tag fibres

The prime-cycle construction supplies \(A_0,B_0\subset\mathbb F_P\). Write \(a_0=|A_0|/P=(1+o(1))a,\ a=e^{-100m}\), and \(\beta=|B_0|/P\). Put \(\phi(t)=\sum_{j=\pm1,\pm2}\exp(2\pi ijt)\) and
\[
 F(x)=\prod_{j<d}(1-m^{-1}\phi(b^jx/P)),\quad
 F'=F\,1_{\{\log F\le50m\}},\quad
 H_*(x)=\prod_{j<d}(1+\phi(b^jx/P)/(4d)).
\]
The set \(A_0\) is obtained by independent inclusion with probabilities \(aF'(x)\). The construction gives \(\|R_{A_0}*R_{B_0}-H_*\|_\infty=o(1)\), \(R_{A_0}\to e\) in probability under \(R_{B_0}\), and \(\mathbb E R_{B_0}^2\le(1+o(1))e^{m/4}+o(1)\). It can simultaneously achieve relative density \(e^{1/8}-o(1)\) on a translate \(V_0\) of a regular positive-constant-radius box of rank \(\lceil m/4\rceil\). The proofs of these joint events admit the additional high-probability tests below in the same rounding. [Prime-cycle endpoint model](Cyclic-endpoint-model-with-a-progression-deficit.md) · [Direct witness \(V_0\)](Hypercontractive-sifting-on-prime-cycles.md) · [Uniform correlation comparison](Cubic-rank-for-cyclic-sifted-correlations.md)

Let \(U\subset Y\) be a Singer difference set. It has size \(h\), and every \(v\ne0\) occurs once as an ordered difference. For completeness, identify \(Y\) with \(\mathbb F_{q^3}^\times/\mathbb F_q^\times\) and use the projective points of the trace-zero plane. Two distinct translates are projective lines meeting in one point. Their underlying planes are distinct because a stabilizing multiplier outside \(\mathbb F_q\) would generate \(\mathbb F_{q^3}\) and its nonzero invariant plane would be the whole field. Thus \(U\) is progression-free. At every nontrivial character \(\xi\) of \(Y\), the difference identity also gives
\[
       |\widehat{\mu_U}(\xi)|^2
       =h^{-2}\left(h+\sum_{v\ne0}\xi(v)\right)=q/h^2.             \tag{1}
\]

Choose a cyclic cap \(T\subset\mathbb F_P\) with density \(\sigma=\exp[-\Theta(\sqrt{\log P})]\), using an integer Behrend cap in an interval of length less than \(P/2\) and thinning if needed. Independently for each \(u\in U\), take a uniformly random affine image \(T_u\) of \(T\) using a translation and a nonzero multiplier. Define
\[
       A=\bigcup_{u\in U}(A_0\cap T_u)\times\{u\},\qquad B=B_0\times Y.
\]
Any three-term progression in \(A\) has constant tag by the cap property of \(U\); its sites lie in a common affine cap \(T_u\) and coincide. This holds for every draw. The sources provide full proofs of the Behrend-scale input. [Elsholtz–Hunter–Proske–Sauermann, Theorem 1.1](https://arxiv.org/abs/2406.12290)

## Simultaneous control of the original density on Bohr sets

Let \(\alpha_{\rm av}=(h/Q)a_0\sigma\), and \(f_A=1_A/\alpha_{\rm av}\) before random renormalization. Let \(\mathcal D\) include **all** translated boxes of rank at most \(m\), with all individual angular radii at least \(m^{-\sqrt{\log m}}\), and include \(G\). This family has size \(\exp[O(m\log N)]\): the frequency lists have at most \(N^m\) choices, each radius gives at most \(N+1\) distinct cuts for a fixed frequency, and there are \(N\) translations. Partitioning the coordinate circles into bins of length at most the minimum radius and subtracting a point of the most populated product bin gives \(\mu(D)\ge\mu_{\min}=\exp[-O(m(\log m)^{3/2})]\), uniformly on this family. Choose a fixed constant in this lower bound large enough for all \(m\).

For \(D\in\mathcal D\) let \(w_D(x)=h^{-1}\sum_{u\in U}1_D(x,u)\). The base Bernoulli rounding can be made to satisfy, simultaneously,
\[
 \left|\mathbb E_x(1_{A_0}(x)/a-F'(x))w_D(x)\right|
     \le P^{-1/4}/a.                                                \tag{2}
\]
Each \(w_D\in[0,1]\) is deterministic and a single site changes the unnormalized average by at most \(1/P\). Hoeffding and a union bound give failure probability \(o(1)\); \(P^{-1/4}/a=o(\mu_{\min}/m^2)\). Include real and imaginary parts of every prime character in the same rounding. This is compatible with a translate \(V_0\) picked after rounding because the entire family of translates is tested.

Condition now on the successful base draw. The mass \(\mathbb E_G f_A1_D\) is the average over \(u\in U\) of independent variables \(|A_0\cap T_u\cap D_u|/(P a_0\sigma)\), each in \([0,1/a_0]\). Its mean is \(\mathbb E_x \mu_{A_0}(x)w_D(x)\). Including also real and imaginary parts of all \(N\) characters gives by bounded differences, with probability \(1-o(1)\), simultaneous deviations at most \(\delta_m=\mu_{\min}/m^2\) for these tests. Indeed each tail is at most \(2\exp[-c h a_0^2\delta_m^2]\), and \(\log(h a_0^2\delta_m^2)=m(\log m)^2-O(m(\log m)^{3/2})\). This dominates the logarithm of the test count by an arbitrarily large factor in the tail exponent.

Taking \(D=G\) gives \(Z=\mathbb E_Gf_A=1+O(\delta_m)\) and \(\alpha=Z\alpha_{\rm av}\). The claimed scale of \(L\) follows because \(\log q=o(\sqrt{\log P})\). Taking \(D=V_0\times Y\) gives \(\mathbb E_D\mu_A\ge e^{1/8}-o(1)\). For every \(D\in\mathcal D\), (2), \(a/a_0=1+o(1)\), and \(F'\le F\) now give
\[
       \mathbb E_D\mu_A
           \le (1+o(1))\mathbb E_D[F(x)\mu_U(y)]+o(1).             \tag{3}
\]
Errors are uniform over \(D\); in particular the final additive error remains \(o(1)\) after conditioning on \(D\).

## The sharp direct lower bound, including mixed characters

Let \(D=z+B(\Gamma,\rho)\) be regular, \(r=|\Gamma|\le m\), with minimum angular radius at least \(m^{-C}\); \(r=0\) is immediate. Fix \(0<\epsilon<1/4\), put \(t=\epsilon/(100r)\), and choose a nonnegative probability kernel \(K\) with mass at least \(1-\epsilon\) on \(B_t\), whose Fourier support is contained in the words
\[
        W=\left\{\sum_{\gamma\in\Gamma} n_\gamma\gamma:
                       \sum |n_\gamma|\le m^{J_C}\right\}.
\]
This follows directly from the product Fejér kernel on the \(r\) chosen characters: use an elementary squared geometric sum of length \(\lceil4/(t\min\rho)\rceil\) in each coordinate and raise the product to an integer power \(O_\epsilon(r\log(2r/(t\min\rho)))\). The concentration proof uses only the Bohr volume lower bound and works in the entire product group. For each fixed \(\epsilon\) a fixed \(J_C\) suffices for all sufficiently large \(m\). [Kernel and short-word lemma](Cubic-rank-for-cyclic-sifted-correlations.md)

Put \(M_D=\mu_{z+B_{1+t}}*K\), a probability density with \(\operatorname{supp}\widehat M_D\subseteq W\). For \(x\in D,\ y\in B_t\), \(x-y\in z+B_{1+t}\). Outer regularity therefore gives the pointwise majorization
\[
               \mu_D\le \frac{1+\epsilon}{1-\epsilon}M_D.           \tag{4}
\]
This one-sided estimate is important because the positive function \(F\mu_U\) can have large pointwise values.

In the Fourier inner product against \(M_D\), every nontrivial \(Y\)-frequency contributes in absolute value at most \(\sqrt q/h\) by (1), \(|\widehat M_D|\le1\), and \(|\widehat F|\le1\). There are at most \((1+2m^{J_C})^r\) words, so their total is \(o(1)\) uniformly for \(r\le m\). On characters trivial on \(Y\), project all \(\Gamma\) onto the prime coordinate. For \(w\in\{0,\pm1,\pm2\}^d\) write \(\gamma(w)=\sum_j w_j b^j\bmod P\). The Fourier coefficient of \(F\) at this frequency has absolute value \(m^{-|\operatorname{supp}w|}\); all other coefficients vanish. The radix dimension lemma bounds the rational dimension of the digit vectors whose images are short words in the projected list by \(K_C r\). Indeed independent digit vectors give distinct bounded-coefficient sums after clipping every coordinate at \(b/4\); using independent coefficients in \([-m^{1/4},m^{1/4}]\), Hoeffding leaves at least half the choices. The number of possible generator words bounds their total. A projection onto pivot coordinates of that span is injective and can only reduce the number of nonzero entries. Hence the sum of the surviving absolute coefficients is at most \((1+4/m)^{K_Cr}\). These arguments allow all frequencies and translations to depend on \(A\). [Dimension and pivot estimates, equations (5)–(6)](Cubic-rank-for-cyclic-sifted-correlations.md)

Combining (3) and (4) gives
\[
 \mathbb E_D\mu_A\le(1+o(1))\frac{1+\epsilon}{1-\epsilon}
                   \big((1+4/m)^{K_Cr}+o(1)\big)+o(1).
\]
For any fixed \(\eta>0\), first choose \(\epsilon\) small enough compared with \(\eta\). A gain \(1+\eta\) requires \(r\gg_{C,\eta}m\). Ranks above \(m\) already meet this conclusion. The match in the stated range of \(\eta\) is supplied by \(V_0\times Y\).

## The individual Fourier biases

The same bounded-difference tests give uniformly at \((\gamma,\xi)\in\widehat G\)
\[
    \widehat{\mu_A}(\gamma,\xi)
        =\widehat{\mu_{A_0}}(\gamma)\widehat{\mu_U}(\xi)+O(\delta_m).
\]
In fact \(\widehat{\mu_{A_0}}(\gamma)=\widehat F(\gamma)+O(m^{-2})\). To see the needed truncation error, under the probability \(F\) the first four moments of \(S=-m^{-1}\sum_j\phi(b^jx/P)\) agree exactly with those of the independent tilted circle variables. All coordinate degrees are at most ten, separated in radix \(b\). Each tilted variable has mean \(4/m^2\) and absolute size at most \(4/m\). Independence gives mean \(4m\) and fourth centered moment \(O((d+d^2)/m^4)=O(m^2)\) for \(S\). Since \(\log F\le S\), the \(F\)-mass of \(\{\log F>50m\}\) is \(O(m^{-2})\). Thus \(\|F-F'\|_1=O(m^{-2})\). Apply (2) with characters and the constant test, including the normalization \(a_0/a=1+O(m^{-2})\). Every nonconstant coefficient on the prime side has size at most \(1/m+O(m^{-2})\), attained up to \(O(m^{-2})\) at each \(b^j\). Equation (1) controls all nontrivial tag characters. This proves the stated peak.

## The correlation after filtering and sifting

Write \(\bar f(x)=\mathbb E_{y\in Y} f_A(x,y)=\mu_{A_0}(x)(h\sigma)^{-1}\sum_{u\in U}1_{T_u}(x)\). Its conditional expectation is \(\mu_{A_0}(x)\). For distinct sites, membership in a random affine copy of \(T\) has nonpositive covariance by two-transitivity; distinct tags use independent copies. Thus for any deterministic nonnegative weight \(w\),
\[
 \mathbb E_{\rm draw}\left|\mathbb E_x(\bar f-\mu_{A_0})w\right|^2
          \le \frac{\|w\|_2^2}{P h a_0^2\sigma}.
\]
Apply this to translated reflections of \(\mu_{B_0}\) and average the bound. It gives
\(\|(\bar f-\mu_{A_0})*\mu_{B_0}\|_2=o(1)\) with probability tending to one because \(P h a_0^2\sigma\beta\to\infty\). Dividing by \(Z\) preserves the error, since \(\|\mu_{A_0}*\mu_{B_0}\|_2^2\to e\). Convolution with \(B=B_0\times Y\) uses only the marginal \(\bar f/Z\). Taking its autocorrelation and using Cauchy–Schwarz therefore shows
\[
                  \sup_{s,v}|H(s,v)-H_*(s)|=o(1).                 \tag{5}
\]
In particular \(H\) has full support for large \(m\), since \(H_*\ge(1-1/d)^d\). The tag projection of \(A\) lies in \(U\), whose difference set is the entire tag group.

To check the level success for the **unconvolved** \(R_A\), fix \(s\) and \(v\ne0\). There is exactly one tag pair \(u,u+v\) in \(U\). Conditional on \(A_0\), the expected value of \(R_{f_A}(s,v)\) is \((Q/h^2)R_{A_0}(s)\). Its variance is at most \(1/(P a_0^4\sigma^2)\): count those \(x\in A_0\cap(A_0-s)\) surviving the two independent filters, use single-site-pair probability \(\sigma^2\), and use nonpositive mutual covariance at distinct \(x\) within each filter. Normalization multiplies the raw count by \(Q/(P h^2a_0^2\sigma^2)\), with \(Q/h^2\le1\). This bound tends to zero uniformly. Under \(R_B\), \(v\) is Haar on \(Y\) and the prime-coordinate law is \(R_{B_0}\). The exceptional \(v=0\) has probability \(1/Q\). Averaging the variance and using Markov, with probability tending to one over filters the \(R_B\)-mass where \(R_{f_A}\) differs by more than \(o(1)\) from \((Q/h^2)R_{A_0}\) tends to zero. As \(Q/h^2\to1\) and \(Z\to1\), the analogy is exact in the limit: \(R_A\to e\) in \(R_B\)-probability. These high-probability events intersect the simultaneous direct tests above.

Since \(\mathbb E R_B^2=\mathbb E R_{B_0}^2\le (1+o(1))e^{m/4}+o(1)\), Cauchy–Schwarz gives \(\mu\{R_A>5/2\}\ge(1-o(1))e^{-m/4}\). This proves the moment claim, while (5) gives the endpoint energy. The only three-term progressions have zero step, so the original normalized progression count is \(1/(N\alpha^2)=o(1)\).

## Rank of the specified sifted correlation

For clarity, the prime-coordinate proof of the \(m^3\) lower bound extends even to mixed characters. Write \(\Psi(s)=\sum_j\phi(b^js/P)\). For \(0<\lambda\le1/8\),
\[
 e^{\lambda\Psi(s)}\le e^{16\lambda^2d}\prod_{j<d}(1+\lambda\phi(b^js/P)).
\]
For any rank-\(r\) translated box \(D\) with \(r\le d\), cover the doubled coordinate arcs by \(O(1)^r\) boxes of side at most the original radii. Subtracting a representative in each nonempty box gives \(|D_2|\le C_0^r|D|\), allowing for the common translation. Apply the same short-word positive kernel on the **undilated centered box**, with outside mass at most \(1/2\). The analogue of (4) bounds \(\mu_D\) by \(2C_0^r\) times a probability density with spectrum in words of polynomial length. The Fourier expansion of the last product in the display lives only on the trivial tag character. Projection of the arbitrary generators onto the prime factor, followed by the radix dimension lemma, bounds its integral against the majorizing density (before multiplying by \(2C_0^r\)) by \((1+4\lambda)^{K_C r}\). Thus for every fixed \(u>0\),
\[
 \Pr_{D}\{\Psi\ge ud\}\le
  2C_0^r(1+4\lambda)^{K_Cr}\exp\big((16\lambda^2-u\lambda)d\big).
\]
If \(\mathbb E_D H\ge1+\eta\), boundedness \(H\le e+o(1)\) gives a fixed positive proportion with \(H\ge1+\eta/2\). Equation (5) and \(\log H_*\le\Psi/(4d)\) force \(\Psi\ge4d\log(1+\eta/3)\) there. Taking \(\lambda\) sufficiently small depending on \(\eta\) proves \(r\gg_{C,\eta}d\). A probability convolution averages translates, so the same lower bound holds for retaining a fixed increase after such smoothing.

For the upper bound impose a sufficiently small fixed radius on all \(d\) natural prime frequencies and leave \(Y\) unrestricted. There \(\phi\) is uniformly close to four on every selected coordinate and \(H\ge1+\eta\) for large \(m\) whenever \(\eta<e-1\). The radius can be shrunk to a regular positive constant. This proves the two stated matching orders.

The construction is global on composite cyclic groups. The attached auxiliary correlation belongs to the specified pair \(B,B\). An alternative endpoint choice in an iteration, a direct increment on an irregular box, or an upper bound for all integer progression-free sets would require additional arguments.
