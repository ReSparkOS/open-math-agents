# What survives on ordinary intervals of integers

**PROVED ON PAPER.** The failure of full-level endpoint enlargement persists when the set and all its endpoints are subsets of an ordinary interval, ordinary signed differences are used, and the indicators are zero-extended outside the interval. There are arbitrarily large \(m\) and sets \(A^*\subseteq[0,N)\) of density \(\alpha\), with \(L=\log(2/\alpha)=100m+O(1)\), for which the canonical full level loses a factor \(\exp(\Omega_C(L^2))\) for every eligible pair, against the proposed \(\exp(O(L\log\sigma))\) at bounded gain. An eligible pair exists at \(\sigma=2\). The normalized progression count including the diagonal is at most \(e^{-2}+o(1)\); the theorem concerns an input with a deficit of progressions. It gives no change to the extremal bound for sets with zero proper progressions.

For the same prime-cyclic construction, retaining the particular original smoothed peak on a Bohr set of rank \(r\) and radius \(\rho\) needs
\[
 r\log(4/\rho)=\Omega(L^3).
\]
Consequently at radius at least \(L^{-O(1)}\) it needs \(\Omega(L^3/\log L)\) frequencies. The quantifier fixes the sifted endpoints. An alternative choice of endpoints, or an earlier direct density increment, can have a different cost. [Cyclic input construction](Cyclic-endpoint-model-with-a-progression-deficit.md) · [Prime-cycle endpoint inequality](Hypercontractive-sifting-on-prime-cycles.md)

## Ordinary signed differences

Start with the prime cycle of order \(P\), and \(A,B\) in the linked construction. Use an integer number \(J\) of complete periods, say \(J=P\), and put \(N=JP\). Let \(A^*\) be the integers in \([0,N)\) with residue in \(A\). For \(|t|<N\), use the normalization
\[
 R_*(t)=\frac{N}{|A^*|^2}\#\{x\in A^*:x+t\in A^*\}.
\]
It satisfies, uniformly for every such signed difference,
\[
 0\le R_*(t)\le R_A(\bar t),\qquad
 \big|R_*(t)-(1-|t|/N)R_A(\bar t)\big|\le\frac1{J\alpha^2}. \tag{1}
\]
In fact \(x\) ranges over an interval of length \(N-|t|\). The surviving residues repeat with period \(P\); the count differs from its length times its periodic mean by at most \(P\). Division by \(N\alpha^2\) gives the error in (1). The first bound follows by comparing to \(J\) full periods. Here \(1/(J\alpha^2)=o(1)\). To count ordinary progressions, choose left endpoint and middle. For each admissible pair of residues giving a cyclic progression there are at most \(J^2\) such choices and at most one possible right endpoint per choice. This proves the asserted normalized deficit with normalization \(N^2\alpha^3\).

For endpoints \(E_1,E_2\subseteq[0,N)\), reducing uniform samples modulo \(P\) gives laws whose densities relative to Haar are bounded by \(N/|E_i|\). This holds because each residue has exactly \(J\) representatives. Independence is preserved. The proof of the prime-cycle endpoint inequality accepts bounded-density probability laws, since it only uses their norm estimates and bounds on the probability of a coincident pair. Consequently if \(\Pr(R_*(X-Y)\ge(127/128)\sigma)\ge 9/10\) at \(\sigma\ge9/8\) and the endpoints have density at least \(e^{-Cm^2}\), then \(\sigma\le H_C\). Against one such endpoint any successful replacement \(K\) must have \(|K|/N\le e^{-c_Cm^2}\).

For \(9/8\le\sigma\le H_C\), the actual full integer level \(S_\sigma^*=\{t\in(-N,N):R_*(t)\ge(127/128)\sigma\}\) has at least \(N e^{-O_C(m)}\) signed differences. Among \(0\le t<N/4\), take the full periods whose residues satisfy \(R_A(\bar t)\ge 2(H_C+1)\). The prime model gives at least \(P e^{-O_C(m)}\) residues, and (1) keeps each such \(t\) in \(S_\sigma^*\). Combining gives the ratio loss above.

For nonvacuous success take each endpoint uniformly on the lifts of \(B\) in the first \(\lfloor J/100\rfloor\) full periods. Its density is \(\exp[-O(m^2)]\), and the difference of the two reduced endpoints has exactly the probability law with Haar density \(R_B\). The cyclic construction gives convergence in probability of \(R_A\) to Euler's number under this law, after discarding the negligible diagonal. By (1) and \(|t|\le N/100\), the threshold \((127/128)2\) is exceeded with probability tending to one. Both integer energies are at most the cyclic energy \(e+o(1)<4\). Under the model difference law \(R_G\), the event \(R_A>5/2\) has probability tending to one; \(\mathbb E R_G^2\le e^{m/4}\). Thus its Haar mass is at least \((1-o(1))e^{-m/4}\) by Cauchy–Schwarz. On \(|t|\le N/4\), each such residue gives \(R_*(t)\ge15/8-o(1)\) by (1), and there are proportionally many complete periods there. With uniform measure on all signed shifts one obtains \(\|R_*\|_m\ge(15/8)e^{-1/4}-o(1)>9/8\).

## A cost for the frequencies of a fixed correlation

In the same prime cycle let \(H=R_A*R_B\) with normalized convolution. The rounding proof in the cyclic construction gives, uniformly away from the zero argument, \(R_A=(1+o(1))R_F,\ R_B=(1+o(1))R_G\). In the convolution at any shift at most two terms involve an exceptional zero. Their total size after division by \(P\) is \(o(1)\), since the densities cost \(e^{O(m^2)}\) and \(P\) grows faster. Thus, uniformly on the prime cycle,
\[
 H(t)=(1+o(1))H_0(t)+o(1),\qquad
 H_0(t)=\prod_{j=0}^{d-1}(1+\tau\phi_j(t)),\quad \tau=1/(4d),\quad d=m^3.
\]
The formula for \(H_0\) follows from the separated Fourier modes of the two product kernels. In particular \(H(0)\to e,\ H_0\le(1+4\tau)^d\le e\), and \(H_0(t)\le\exp(\tau\Psi(t))\).

At any fixed \(0<\lambda\le1/8\), the inequality \(e^{\lambda\Psi}\le e^{16d\lambda^2}\prod_j(1+\lambda\phi_j)\) and the absence of signed frequency relations give \(\mathbb E_{\rm Haar} e^{\lambda\Psi}\le e^{16d\lambda^2}\). For a sufficiently small fixed \(\lambda>0\), Markov's inequality then shows that \(H_0\ge 11/10\) on a set of Haar mass at most \(e^{-c d}\): there \(\Psi\ge 4d\log(11/10)\). If any translate of a set \(D\) has mean \(H\ge6/5\), a fixed positive proportion of that translate must have \(H_0\ge11/10\), since the supremum is bounded. Hence \(|D|/P\le e^{-c'd}\). Additional convolution of \(H\) by any probability density averages translates and preserves this implication. For the chord convention \(|1-\gamma(t)|\le\rho\), start with the same \(r\) characters at radius two, which gives the full group. Dilating by \(\rho/2\) in the Bohr volume bound gives Haar mass at least \((\rho/8)^r\). Hence \(r\log(8/\rho)\gtrsim d\). Since \(\log(8/\rho)\le2\log(4/\rho)\) for \(0<\rho\le2\), this proves the stated rank–radius bound. [Raghavan, Appendix A](https://arxiv.org/html/2603.27045v3#A1)

**COMPUTED.** The period-lift checker counts ordinary ordered pairs and progressions directly, tests (1) on every signed shift in three finite cases and verifies the projection identity used for the endpoint energies. These finite controls are separate from the asymptotic proofs. [Exact checker](../work/phase18_integer_period_lift.py)

