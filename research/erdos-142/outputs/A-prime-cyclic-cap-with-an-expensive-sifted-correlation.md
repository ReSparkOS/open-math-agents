# A progression-free set whose sifted correlation costs a power of the ambient volume

**PROVED ON PAPER.** There are arbitrarily large primes \(P\) and actual sets \(A,B\subset\mathbb F_P\) with the following properties. Use normalized counting measure, write \(\mu_D=1_D/\mu(D)\), \(R_D(t)=\mathbb E_x\mu_D(x)\mu_D(x+t)\), and \(H=R_A*R_B\).

* \(A\) has **no nonconstant three-term progression**, including wrapped progressions. Its density is \(\alpha=\exp[-\Theta(\sqrt{\log P})]\).
* The same \(B\) can be used for both sifted endpoints. At level \(\sigma_*=3/2\), \(\mathbb P_{t\sim R_B}[R_A(t)\ge(127/128)\sigma_*]\ge127/128\). The endpoint energy is \(H(0)=\mathrm e+o(1)<2\sigma_*\), and \(\|R_A\|_p>9/8\) for some \(p=O((\log P)^{1/3})\). The endpoint density is \(\exp[-O((\log P)^{2/3})]\), within the global sifting density floor. These are the global conditions in Raghavan's Lemma 3.3.
* Fix \(0<\eta<\mathrm e-1\). **Every** nonempty region on which \(H\) averages at least \(1+\eta\) has at most \(P^{1-c_\eta}\) points for some constant \(c_\eta>0\). This also holds after any further convolution of \(H\) by a probability density. In particular a translated Bohr set of radius \(\rho\le1/16\) retaining this average needs rank \(\gg_\eta\log P/\log(2+1/\rho)\). This order of rank is sharp even allowing arbitrary frequencies.
* The **original set \(A\)** has density at least \((\exp(1/8)-o(1))\alpha\) on a translate of a regular Bohr set of constant radius and rank \(O((\log P)^{1/3})\). This region has at least \(P\exp[-O((\log P)^{1/3})]\) sites.

Thus an eligible witness for sifting can cost a polynomial fraction of the ambient group to follow, even though a direct increment in the very same progression-free set costs much less. The result is about a specified pair of endpoints and does not give a bound on all choices of endpoints or on \(r_3(N)\). Taking integer representatives gives a progression-free subset of an interval. All assertions about the smoothed function here are on the prime cycle. [Raghavan, §3](https://arxiv.org/html/2603.27045v3#S3)

## The input before enforcing progression-freeness

Write \(d=m^3\), fix the radix \(b=128\), and take \(b^{d+1}<P<2b^{d+1}\) prime. Use the previous prime-cycle construction with actual sets \(A_0,B_0\), densities \(a=\exp[-100m+o(1)]\), \(\beta=\exp[-25m^2+o(1)]\), and natural frequencies \(b^j\), \(0\le j<d\). We spell out the change of parameters. Distinct frequency vectors in \(\{0,\pm1,\pm2\}^d\) have distinct images, and the cyclic mean of every trigonometric polynomial of coordinate degrees at most eight agrees with its torus mean. Reduction modulo \(b\), then division by \(b\), proves this because \(8<b-1\) and the radix sum has magnitude below \(P\). Those degrees suffice for all the two-site truncation estimates, the progression deficit computation, the first two moments under the correlation tilt, and the direct increment in the cited proofs. The rounding tolerances there are still \(o(a^k\beta^k)\) for every fixed \(k\), since \(\log P\asymp m^3\). The separate high-order hypercontractive estimate from the earlier work is not needed here. [Prime-cycle construction and moment calculations](Cyclic-endpoint-model-with-a-progression-deficit.md) · [Direct increment, final section](Hypercontractive-sifting-on-prime-cycles.md)

In particular \(R_{A_0}\to\mathrm e\) in probability under \(R_{B_0}\), \(\mathbb E R_{B_0}^2\le (1+o(1))\exp(m/4)+o(1)\), and \(A_0\) has a fixed translate \(V_0\) with the direct gain claimed above. In the second-moment comparison the exceptional difference zero contributes at most \(1/(P\beta^2)=o(1)\). The sifted function \(H_0=R_{A_0}*R_{B_0}\) differs uniformly by \(o(1)\) from
\[
 H_*(x)=\prod_{j<d}(1+\phi_j(x)/(4d)),\qquad
 \phi_j(x)=2\cos(2\pi b^jx/P)+2\cos(4\pi b^jx/P).
\]
Multiplying the product coefficients gives this comparison as in the earlier proof. Terms in the convolution involving difference zero contribute at most \(P^{-1}\exp(O(m^2))=o(1)\). In particular \(\|H_0\|_\infty\le\mathrm e+o(1)\) and \(H_0(0)=\mathrm e+o(1)\). [Uniform comparison](Cubic-rank-for-cyclic-sifted-correlations.md)

## A mask that preserves both progressions and typical differences

**PROVED ON PAPER.** Fix the prime power \(q=4096\), \(Q=q^2+q+1\), and \(h=q+1\). There is a subset \(U\) of the cyclic group of order \(Q\) of size \(h\) in which each nonzero difference occurs exactly once as an ordered difference. Here is the Singer construction. The group \(\mathbb F_{q^3}^{\,*}/\mathbb F_q^{\,*}\) is cyclic of order \(Q\). Take as \(U\) the projective points of the trace-zero plane. Its \(q+1\) points and those of any nonidentity multiplicative translate intersect in exactly one point. Indeed two distinct planes in dimension three intersect in a line. If a multiplier outside \(\mathbb F_q\) stabilized the plane, invariance under its generated algebra \(\mathbb F_{q^3}\) would force a nonzero invariant subspace to be the entire field. Thus the planes are distinct. In particular \(U\) is progression-free, since a nonconstant progression would repeat one ordered difference.

For a real profile use the arcsine probability density on an open interval of width \(w=1/2\), centered at zero. Its autocorrelation at a lag of magnitude \(t<w\) is at least \(1/(\pi w)=2/\pi\). In coordinates \((0,w)\), put \(\ell=w-t\). The integrand on \((0,\ell)\) is at least
\[
 1/(\pi^2 w\sqrt{x(\ell-x)}),
\]
because \((w-x)(x+t)\le w^2\). Its integral gives the claimed bound. Clip the arcsine density at a finite height and renormalize it to integral one, declaring the endpoints zero. Fix the clipping height large enough that its autocorrelation exceeds \(0.60\) off a set of length less than \(10^{-5}\) in \((-1/2,1/2)\). Existence follows by monotone convergence before renormalization, using \(2/\pi>0.60\); one may instead use \(0.61\) for a margin. Call the resulting bounded function of bounded variation \(g\), extended by zero outside its interval.

On the circle of circumference one, form a mean-one profile \(W\) by placing \((Q/h)g(Qz-u)\) at the positions \(u/Q\), \(u\in U\), with periodic extension. The intervals have disjoint interiors. Sample this profile on the grid \(k/P\) and divide by its grid mean to make a probability density \(W_P\) on \(\mathbb F_P\). The grid mean tends to one and \(\max W_P\le K\) for a fixed finite \(K\). In all estimates \(q,g,K\) remain fixed as \(m\to\infty\).

For a displacement \(v/P\), let \(j\) be its nearest tag difference, namely the nearest integer to \(Qv/P\), reduced modulo \(Q\), with fractional remainder \(s\in[-1/2,1/2]\). For \(j\ne0\) only one ordered tag pair can occur. The continuous mean of \(W(z)W(z+v/P)\) is \((Q/h^2)\int g(y)g(y+s)\,dy\). The corresponding grid mean \(L_P(v)=\mathbb E_z W_P(z)W_P(z+v)\) differs by \(O(1/P)\), uniformly, since the functions in this Riemann sum have uniformly bounded variation. Consequently all but a fraction \(<10^{-4}\) of grid displacements have \(j\ne0\) and \(L_P(v)>0.59\), for large \(P\). To handle discretization of the exceptional level set one can choose a continuity value strictly between \(0.60\) and \(0.61\) in the clipping argument; convolution of the bounded profile with its reflection is continuous. The central tag accounts for \(1/Q+o(1)\) of displacements.

## Constructing the cap and preserving the smoothed count

Take a cap \(T\subset\mathbb F_P\) of density \(s_0=\exp[-\Theta(\sqrt{\log P})]\). A Behrend set in an interval of length less than \(P/2\) embeds without wrapped progressions and can be thinned to this size. For each \(u\in U\) take an independent uniform affine copy \(T_u\) of \(T\), using both a nonzero multiplier and a translation. Independently choose \(\lambda\ne0,\tau\) uniformly on \(\mathbb F_P\). At \(x\in A_0\) put \(z_x=\lambda x+\tau\). If \(W_P(z_x)>0\), let \(u\) be its unique tag. Keep \(x\) only if \(x\in T_u\), and then independently with probability \(W_P(z_x)/K\). Call the output \(A\) and leave \(B=B_0\). [Behrend-scale caps, Theorem 1.1](https://arxiv.org/abs/2406.12290)

Every realization is a cap. Indeed, the tagged phases of a modular progression have a relation modulo \(Q\) after multiplying their circle coordinates by \(Q\). Each differs from its integer tag by strictly less than \(1/4\) modulo \(Q\). The error in the midpoint equation has magnitude strictly below one and is an integer, hence vanishes. All three tags form a progression in \(U\) and coincide. The three sites then belong to the same cap \(T_u\).

**LEAN-CHECKED.** Lean 4.33.1 verifies the strict quarter-arc rounding and the implication from the tag and fiber cap hypotheses to progression-freeness. The estimates on the density, the sifted count and the size of its large-value regions are proved on paper. [Lean source](TaggedArcCap.lean) · [Axiom report](../work/phase51_tagged_arc_lean.log)

Write \(f=\mu_{A_0}\) and \(F=K1_A/(a s_0)\), temporarily using deterministic normalization. Each \(F(x)\) has expectation \(f(x)\), and distinct \(F(x),F(x')\) have nonpositive covariance. To see this, given the phases, inclusion in different copies of \(T\) is independent. Within the same copy, two distinct sites have joint inclusion probability at most \(s_0^2\) by two-transitivity. The independent site sampling supplies the two profile factors. Averaging those two factors over the common affine map samples \(W_P\) at two distinct sites without replacement and so gives at most its squared mean. Furthermore \(\mathbb E F(x)^2\ll1/(a^2 s_0)\). For every nonnegative deterministic test \(D\),
\[
 \operatorname{Var}\langle F,D\rangle\ll
       \|D\|_2^2/(P a^2s_0).
\]
Apply this to \(D=1\), to the uniform law on \(V_0\), and to each translated reflection of \(\mu_B\), averaging the last estimates. With probability tending to one, \(Z=\mathbb EF=1+o(1)\) (here \(\mathbb E\) means spatial mean), the density gain on \(V_0\) is preserved up to \(o(1)\) in normalized units, and \(\|(F-f)*\mu_B\|_2=o(1)\). All denominators dominate the costs: \(\mu(V_0)^{-1}=\exp(O(m))\), \(\beta^{-1}=\exp(O(m^2))\), \(a^{-1}=\exp(O(m))\), \(s_0^{-1}=\exp(O(m^{3/2}))\), whereas \(P=\exp(\Theta(m^3))\).

On that event \(\mu_A=F/Z\). Since \(\|f*\mu_B\|_2^2=H_0(0)=O(1)\), normalization changes the convolved law by \(o(1)\) in \(L^2\). The autocorrelation of this convolution is exactly \(H\). Cauchy–Schwarz gives \(\|H-H_0\|_\infty=o(1)\), and the density of the resulting \(A\) is \(a s_0Z/K\).

## Why the same endpoints still pass sifting

For a fixed displacement \(t\ne0\), write \(a_t(x)=f(x)f(x+t)\). When \(v=\lambda t\) has a nonzero nearest tag difference, all eligible pairs use the same two distinct tags. Conditional on \(\lambda,\tau\), the mean of \(R_F(t)\) is
\[
 M(t)=\mathbb E_x a_t(x)W_P(\lambda x+\tau)W_P(\lambda x+\tau+v).
\]
Its conditional variance is at most \(C/(Pa^4s_0^2)\). Two different eligible input sites use distinct sites in each of the two independent copies of \(T\). Their four site-sampling decisions are distinct as well, since the two tags differ. Their covariances are therefore nonpositive. Each unnormalized double inclusion has probability at most \(s_0^2\), giving the bound after the normalization defining \(F\).

There is also a uniform phase-discrepancy estimate
\[
 \mathbb E_{\lambda,\tau}|M(t)-R_{A_0}(t)L_P(\lambda t)|^2
 \ll \|a_t\|_2^2/P \ll 1/(P a^4).
\]
Here define \(M(t)\) by the displayed formula for all phases, whether or not the conditional-mean interpretation holds. The functions \(C_v(z)=W_P(z)W_P(z+v)\) have discrete total variation bounded by a constant, uniformly in \(v,P\). By summation by parts their normalized Fourier coefficients are \(O(1/(1+|k|_P))\) for \(k\ne0\), with \(|k|_P\) the least absolute residue. Averaging over \(\tau\) removes cross terms in the Fourier expansion. Bound each \(|\widehat C_{\lambda t}(k)|^2\) by its uniform envelope and use that \(\lambda k\) is uniform over nonzero frequencies, giving \(\|a_t\|_2^2/(P-1)\) for the averaged squared coefficient of \(a_t\). The squared envelope is summable. This does not assume independence of \(\lambda t\) and \(\lambda k\).

Now sample \(t\) with density \(R_B\), independently of the construction. The atom \(t=0\) has probability \(1/(P\beta)=o(1)\). At other \(t\), \(\lambda t\) is uniform nonzero before selecting the construction. The probability of a bad phase is at most \(10^{-4}+o(1)\). Moreover \(R_{A_0}(t)>2.60\) with probability \(1-o(1)\). On good phases the two variance bounds give \(R_F(t)=R_{A_0}(t)L_P(\lambda t)+o(1)\) in probability, and \(2.60\cdot0.59>1.53\). Thus the expected \(R_B\)-mass of failures of \(R_F(t)>1.52\) is at most \(10^{-4}+o(1)\). Markov's inequality gives a realization simultaneously satisfying the high-probability conclusions above and with failure mass below \(1/128\). After normalization by \(Z^2=1+o(1)\), \(R_A(t)>3/2\) on that success event.

If \(S=\{R_A>3/2\}\), Cauchy–Schwarz and the endpoint second moment give \(\mu(S)\gg\exp(-m/4)\). Therefore \(\|R_A\|_{4m}\ge(3/2)\mu(S)^{1/(4m)}>9/8\) for large \(m\). Since \(A\) is a cap, its normalized cyclic progression count is exactly \(1/(P\alpha^2)=o(1)\).

## Cost of preserving the auxiliary peak

**PROVED ON PAPER.** Put \(\Psi=\sum_{j<d}\phi_j\). For \(0<\lambda\le1/8\), the inequality \(\log(1+y)\ge y-y^2\) at \(|y|\le1/2\) and the exact mean of the product give
\[
 \mathbb E\exp(\lambda\Psi)
 \le e^{16\lambda^2d}\mathbb E\prod_j(1+\lambda\phi_j)
 =e^{16\lambda^2d}.
\]
Since \(H_*\le\exp(\Psi/(4d))\), every fixed positive increase of \(H_*\) above one occurs on Haar mass at most \(\exp(-c_\eta d)\), by exponential Markov. Uniform approximation by \(H_*\) and \(\|H\|_\infty\le\mathrm e+o(1)\) imply that any set on which \(H\) averages at least \(1+\eta\) has at least a fixed proportion of its sites above \(1+\eta/2\); its Haar mass is thus \(O_\eta(\exp(-c_\eta d))\). Because \(\log P=\Theta(d)\) for the fixed radix, this proves the claimed power cost. A further probability convolution averages translates, so the uniform size bound persists.

For a Bohr set of rank \(r\) and common angular radius \(\rho\) in turns, the pigeonhole bound is \(\mu(V)\ge\lceil 1/\rho\rceil^{-r}\): partition each coordinate circle into that many intervals, and subtract a representative of the largest box. This gives the lower rank bound. Conversely, pick independent uniform frequencies of \(\mathbb F_P\). Any fixed nonzero site obeys one constraint of radius \(2\rho\) with probability at most \(4\rho+1/P\). For \(1/P\le\rho\le1/16\), \(O(1+\log P/\log(2+1/\rho))\) such constraints have expected number of surviving nonzero sites below one. Some Bohr set is the singleton zero, which attains the peak. It stays a singleton under shrinking the radius anywhere in \([\rho,2\rho]\); a regular radius can be chosen there. For \(\rho<1/P\) one nonzero frequency suffices. In particular with \(L=\log(2/\alpha)\), the sharp cost is order \(L^2\) at fixed small radius and order \(L^2/\log L\) at radius \(L^{-C}\) for fixed \(C>0\). These scale statements describe this cap and level; the less costly direct density increment is essential to their interpretation.

The upper rank order can also be attained on a growing set. Choose a fraction \(c<1\) with \(2c-1>\log(1+\eta)\), and put \(k=\lceil cd\rceil\). There is a fixed \(\theta>0\) such that forcing the first \(k\) natural phases to have norm at most \(\theta\) gives \(H>1+\eta\) throughout for sufficiently large \(m\). Indeed their \(\phi_j\) can be made arbitrarily close to 4, the others are at least \(-4\), and \(\log H_*=(4d)^{-1}\sum_j\phi_j+O(1/d)\) uniformly. For \(0<2\rho\le\theta\) put \(h_0=1+\lfloor\log_b(\theta/(2\rho))\rfloor\). Impose the radius \(2\rho\) on \(b^{i h_0}\) for \(0\le i\le\lfloor(k-1)/h_0\rfloor\). Every intervening natural phase has norm at most \(b^{h_0-1}2\rho\le\theta\). Shrinking to a regular radius in \([\rho,2\rho]\) still contains every \(|x|\le\rho P/b^k\). For fixed sufficiently small radius or inverse-polynomial radius in \(L\), this supplies at least \(P^{1-c-o(1)}\) sites at the sharp order of rank. This demonstrates the volume scale with a region growing as a positive power of the prime.

## Consequence of a hypothetical subcubic rank bound

**PROVED ON PAPER, conditional.** Suppose that for **every** actual cap of density \(\alpha\) and **every** eligible global pair of sifted endpoints at the above fixed level, there is a translate of a Bohr set of rank \(O(L^\kappa)\) and radius at least \(L^{-C}\) on which the specified correlation averages at least \(1+\eta\). Here \(L=\log(2/\alpha)\), and \(C>0,\ 0<\kappa<3,\ 0<\eta<\mathrm e-1\) are fixed. Even without iterating this hypothesis, it would imply
\[
 r_3(N)\le N\exp\!\left[-c'\left(\frac{\log N}{\log\log N}\right)^{1/\kappa}\right].
\]
For fixed positive lower radius, the same argument omits the \(\log\log N\) divisor.

To see this for any sufficiently large \(N\), choose \(2N<P<4N\) prime and \(m\) a sufficiently small constant times \((\log P)^{1/3}\), rounded down. Now \(128^{m^3+1}<P\) and \(\log P=\Theta(m^3)\), which are the only size hypotheses used above. Choose the input filter \(T\) to be a largest progression-free subset of \([0,N)\), embedded in \(\mathbb F_P\). Write \(t=\log(P/|T|)\); Behrend gives \(t=O(\sqrt{\log P})\), so all concentration estimates still tend to zero. The output cap has \(L=t+100m+O(1)\), and \(p=4m=O(L)\) with \(-\log\beta=O(m^2)=O(L^2)\) as required for eligibility. Our size bound and the Bohr volume lower bound force \(\log P\ll L^\kappa\log(2+L)\). Inverting and subtracting \(100m+O(1)\) yields \(t\gg(\log P/\log\log P)^{1/\kappa}\), because \(\kappa<3\) and \(m=O((\log P)^{1/3})\). This proves the conditional bound for the original integer interval. A direct density gain for \(A\), or an assertion allowing the proof to choose a different pair of endpoints, escapes this implication.
