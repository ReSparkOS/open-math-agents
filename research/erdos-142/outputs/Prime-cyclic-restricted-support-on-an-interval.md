# An interval supports the sifted differences in a prime cyclic group

**PROVED ON PAPER.** Fix \(b=128\), let \(d=m^3\), and take any prime \(P>b^{3d}\). On \(G=\mathbb Z/P\), with Haar probability, there are sets \(A\) of density \(\alpha=(1+o(1))e^{-100m}\) with normalized three-term progression mass at most \(e^{-2}+o(1)\) and \(\|R_A\|_m>9/8\). Here \(R_A(t)=\mathbb E_x\mu_A(x)\mu_A(x+t)\), \(\mu_A=1_A/\alpha\). Put \(S_\sigma=\{R_A\ge(127/128)\sigma\}\).

* For each fixed \(C>0\), suppose both endpoints have densities at least \(e^{-Cm^2}\) and at least nine tenths of their independent differences lie in \(S_\sigma\), with \(\sigma\ge9/8\). Then \(\log\sigma=O_C(1)\), both log inverse endpoint densities are \(\Theta_C(m^2)\), and \(\mu(S_\sigma)\ge e^{-O_C(m)}\). The logarithm of the size of the full level relative to either endpoint is consequently \(\Omega_C(m^2)\).
* At \(\sigma=3/2\), an explicit ordinary interval \(W\) of log inverse density \(O(m^2)\) supplies **both** endpoints. Its difference energy \(\langle R_A,R_W\rangle=e+o(1)<3\). Put \(S'=S_{3/2}\cap(W-W)\). A proportion \(1-o(1)\) of independent \(W-W\) differences lie in \(S'\), and \(|S'|=(2-o(1))|W|\). With the whole group as the translating set, the size cost in Theorem 4.9 is
\[
 \log(2P/|W|)\log(2|S'|/|W|)=O(m^2).
\]

This gives the two different outcomes on the same genuine prime cyclic group. The interval is very narrow, with relative length \(\exp[-\Theta(m^2)]\). The result concerns the support size in the global sifting argument; applying it as a density increment on a local Bohr set would require additional radius control. [Raghavan, Lemma 3.3 and Theorem 4.9](https://arxiv.org/html/2603.27045v3#S4) · [Earlier global model with growing frequency base](Cyclic-endpoint-model-with-a-progression-deficit.md)

**PROVED ON PAPER.** The same realization can also be chosen to have a direct density increase by a factor of at least \(e^{1/8}-o(1)\) on a translate of a rank-\(\lceil m/4\rceil\) regular Bohr set of fixed positive radius. Apply the positive weight \(\Omega\) and the one additional rounding observable in the [direct increment proof](Hypercontractive-sifting-on-prime-cycles.md). That proof uses coordinate degrees at most eight, which radix 128 separates. Its bound on the lost weighted mass for a cutoff of \(50m\) also holds for the larger cutoff of \(100m\) used here. The regular Bohr set gives the density increase. The interval \(W\) gives the separate cost estimate for the support of differences.

## The actual set and its Fourier score

**PROVED ON PAPER.** Write \(\phi(t)=2\cos(2\pi t)+2\cos(4\pi t)\), \(a_i=b^i\) for \(0\le i<d\), \(s=1/m\), and \(T(x)=\sum_i\phi(a_i x/P)\). Use the weight \(F(x)=\prod_i(1-s\phi(a_i x/P))\). Character orthogonality gives exact circle-product integrals for every trigonometric polynomial of degree at most 12 per digit: no nonzero sum \(\sum_i k_i b^i\), \(|k_i|\le12\), is zero modulo \(P\). This follows first from its absolute size and then by successive reduction modulo \(b\). The same argument applies separately in two independent variables. In particular \(\mathbb EF=1\),
\[
 R_F(t)=\prod_i(1+s^2\phi(a_i t/P)),\qquad
 \mathbb E_{x,t}F(x-t)F(x)F(x+t)=(1-2s^3)^d.
\]
The factor \(1-2s^3\) uses the two frequencies \(\pm1\) whose doubles also belong to \(\{\pm1,\pm2\}\).

Here are bounds for passing to a set. Truncate \(F\) to \(F'=F1_{F\le e^{100m}}\). Since \(|\phi|\le4\) and has mean zero, Hoeffding's exponential bound applied on the single circle gives \(\int(1-s\phi)^4\le e^{128s^2}\). The fourth moment factorizes by the digit identity. Consequently \(\|F-F'\|_2\le e^{-36m}\), while \(\|F\|_2=(1+4s^2)^{d/2}\le e^{2m}\). Cauchy–Schwarz gives \(\|R_F-R_{F'}\|_\infty\le2e^{-34m}\). The minimum of \(R_F\) is at least \((1-4s^2)^d\ge e^{-5m}\) for large \(m\).

Include each site independently with probability \(e^{-100m}F'(x)\). In the raw density, any raw shift correlation, and the raw three-term count, changing one indicator changes the corresponding observable by at most \(3/P\). McDiarmid's inequality at tolerance \(P^{-1/4}\), followed by a union bound over \(P+2\) observables, gives a simultaneous realization. At nonzero shifts the two endpoint indicators are independent; in the progression count the only coincidence is at step zero and its raw expectation error is at most \(1/P\). Dividing by the realized density and normalizing each observable therefore gives
\[
  \log R_A(t)=T(t)/m^2+o(1)\quad(t\ne0)
\]
uniformly. In fact \(R_A(t)/R_F(t)=1+o(1)\) uniformly there; the displayed logarithmic error uses \(d s^4=1/m\). The progression count upper bound follows from \(0\le F'\le F\). At zero \(R_A(0)=1/\alpha\).

For the required input moment use the probability density \(D_h=\prod_i(1+h\phi_i/m)\), with \(\phi_i(x)=\phi(a_i x/P)\). Digit orthogonality gives \(\langle R_F,D_h\rangle=(1+4h/m^3)^d\) and \(\mathbb ED_h^2=(1+4h^2/m^2)^d\). Interpolating \(L^1,L^2\) gives \(\|D_h\|_{m/(m-1)}\le(\mathbb ED_h^2)^{1/m}\). The zero site contributes \(o(1)\) to either correlation against \(D_h\) since \(D_h(0)\le e^{O_h(m^2)}\). Hölder therefore gives \(\liminf\|R_A\|_m\ge e^{4h-4h^2}\); take \(h=1/2\).

The same tilts provide the lower estimate for the size of a bounded full level. Under \(D_h\), \(T\) has mean \(4h m^2\) and variance \(O_h(d)\) by exact first and second moments. Given a fixed maximum level, choose fixed \(h\) so the mean exceeds the corresponding threshold by \(m^2\). With probability \(1-o(1)\), the off-zero point lies above the threshold. Cauchy–Schwarz and the displayed second moment give Haar mass at least \(e^{-O_h(m)}\).

## Transferring the bound for arbitrary endpoints

**PROVED ON PAPER.** This step bounds arbitrary subsets on one cyclic group; their coordinates are never assumed independent. On the circle let \(J_u=1+u\phi\), \(0\le u\le1/8\). This is nonnegative, has integral one and satisfies \(J_u*J_v=J_{uv}\). For nonnegative \(f\) of mean one, Parseval on the four frequencies and Pinsker give
\[
 \|J_u*f\|_2^2\le1+4u^2\|f-1\|_1^2\le1+8u^2\operatorname{Ent}(f).
\]
Jensen applied under density \(f\) gives \(\log\|f\|_p\ge(p-1)\operatorname{Ent}(f)/p\). Taking \(p=1+8u^2\le2\) gives \(\|J_u*f\|_2\le\|f\|_p\). The estimate extends by positivity to signed inputs and tensorizes by Minkowski.

Fix \(v_0=1/8\). The joint density
\[
 c(x,z)=\prod_i J_{v_0}(z_i-a_i x/P),\qquad x\in G,\ z\in\mathbb T^d,
\]
has both marginals Haar. Integration in \(z\) is coordinatewise; averaging in \(x\) uses the bounded-digit identity. Write \(Cf(z)=\mathbb E_x c(x,z)f(x)\); Jensen gives contraction on every \(L^p\). For \(\lambda=v_0^2 uv\), integration in the auxiliary variables gives the exact factorization
\[
 \mathbb E_{x,y} f(x)g(y)\prod_i J_\lambda(a_i(x-y)/P)
 =\left\langle J_u^{\otimes d}*Cf, J_v^{\otimes d}*Cg\right\rangle .
\]
Each coordinate has four multipliers \(v_0,u,v,v_0\) on the same four frequencies. For independent uniform endpoints of log inverse densities \(k,e_0\), and \(0<\lambda\le1/8\), the inequality \(e^{\lambda\phi}\le e^{16\lambda^2}(1+\lambda\phi)\) now yields
\[
 \Pr[T(X-Y)\ge t]\le
 \exp[-\lambda t+16d\lambda^2+8u^2k+8v^2e_0]
 \quad (u,v\le1/8,\ uv=\lambda/v_0^2).
\]
For any fixed budget \(C\), the coincidence probability is at most \(1/|E|=o(1)\) if the second endpoint has log inverse density \(e_0\le Cm^2\). On successful nonzero differences \(T\ge m^2(\log((127/128)\sigma)-o(1))\). For \(k,e_0\le Cm^2\), take \(\lambda=1/m\) and \(u^2=v^2=\lambda/v_0^2\); success forces \(\log\sigma=O_C(1)\).

For the size bound use any fixed \(0<a<\log((127/128)(9/8))\). Take \(\lambda=\delta/m\), with \(16\delta<a/4\), and put \(u^2=D\lambda/v_0^2,\ v^2=\lambda/(Dv_0^2)\). First take constant \(D\) so large that \(8C/(Dv_0^2)<a/4\), then \(c_C>0\) so small that \(8Dc_C/v_0^2<a/4\). If \(k\le c_Cm^2\), the displayed probability is exponentially small in \(m\). This contradicts success and proves the log size bound for the first endpoint; interchange the endpoints for the second. The same estimate covers successful enlarged first endpoints without an a priori size floor. This proves the full-level assertions.

## Why one interval is enough with a smaller support

**PROVED ON PAPER.** Take \(r=\lfloor m^2/4\rfloor\), \(h=\lfloor P/b^r\rfloor\), \(W=\{0,\ldots,h-1\}\). First use two independent continuous uniforms on \([0,b^{-r})\), with difference \(t\). For \(i<r\), \(|b^it|\le b^{i-r}\); their sum is less than \(1/(b-1)\). The bound \(0\le4-\phi(z)\le20\pi^2 z^2\) follows from \(1-\cos u\le u^2/2\). Hence the first \(r\) factors of \(R_F(t)\) lie within a multiplicative \(1+o(1)\) of \((1+4/m^2)^r\to e\), uniformly.

The fractional part of \(b^rt\) is Haar, as the difference of two independent full circle uniforms. The tail product over \(i\ge r\) consequently has exact mean 1 and second moment \((1+4/m^4)^{d-r}=1+o(1)\), again by bounded digits. This proves convergence of the model correlation to \(e\) in probability and in mean. The same calculation holds for one uniform \(t\) in \([-b^{-r},b^{-r})\), which covers two periods after multiplication by \(b^r\).

To pass to \(W\), couple \(V/b^r\) to \(\lfloor hV\rfloor/P\) for one uniform \(V\in[0,1)\); their difference is at most \(2/P\). Coupling two such variables gives error \(4/P\) for their difference. A uniform draw from \(W-W\) also couples within \(4/P\) of the uniform continuous interval of twice the width by linear rescaling and rounding. The logarithmic derivative of the model correlation has magnitude at most \(12\pi s^2\sum_{i<d} b^i/(1-4s^2)=O(s^2 b^d)\); hence the relative approximation is uniform. Finally the difference probability of the exceptional zero site is \(1/h\), with contribution \(1/(h\alpha)=o(1)\) to the energy. The actual set thus gives energy \(e+o(1)\), success \(1-o(1)\), and \(S'\) occupies \(1-o(1)\) of \(W-W\). Since \(|W-W|=2h-1\), the size assumption \(|W|/|S'|\le1\) holds for all sufficiently large \(m\).

**COMPUTED.** A standard-library rational check verifies bounded-digit embedding, the progression and moment identities, and the four-multiplier identity on an actual prime group. The interval limit, measure concentration and statements over all endpoint pairs follow from the proofs above. [Checker](../work/phase18_prime_interval_support.py) · [Transcript](../work/phase18_prime_interval_support.log)
