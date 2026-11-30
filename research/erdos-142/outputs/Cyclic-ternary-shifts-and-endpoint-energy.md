# Successful shifts force large endpoint energy for ternary digit sets

**PROVED ON PAPER.** Let \(G=\mathbb Z/3^n\mathbb Z\), and let \(C\) consist of the integers whose \(n\) ordinary ternary digits all belong to \(\{0,1\}\). There are absolute constants \(c>0,\eta>0,C_0>0\) with the following property for all sufficiently large \(n\). Take *any* \(A\subseteq C\) of relative size \(\rho=|A|/|C|\ge e^{-\eta n}\). For independent random endpoints \(X,Y\) with any distributions on \(G\), define
\[
 R_A(t)=\frac{|G|\,|A\cap(A+t)|}{|A|^2},\qquad
 M_X=\mathbb E R_A(X-X'),\quad M_Y=\mathbb E R_A(Y-Y'),
\]
where each primed variable is an independent copy. Then
\[
 \Pr(R_A(X-Y)\ge1)\ \le\ C_0e^{-cn}\sqrt{M_XM_Y}. \tag{1}
\]
Thus an endpoint pair with fixed positive success probability and both energies at most \(C_1\sigma\) must have \(\log\sigma=\Omega(n)\), for fixed \(C_1\). This covers the global success threshold \((127/128)\sigma\) of the sifting lemma when \(\sigma\ge9/8\). As \(L=\log(2|G|/|A|)=\Theta(n)\), the existing \(O(L^4)\) cost in this case fits a budget \(O(L^3\log\sigma)\). The statement concerns the original cyclic input. An arbitrary later step on a Bohr set has different densities and normalizations. [Raghavan, Lemma 3.3 and Proposition 4.2](https://arxiv.org/html/2603.27045v3)

## Balanced digits and a shift detector

Write \(t=\sum_{i=0}^{n-1}d_i3^i\bmod 3^n\) uniquely with \(d_i\in\{-1,0,1\}\), and let \(Z(t)\) count the zero digits. A pair of digits with difference zero has two choices and either other difference has one choice. Hence
\[
 |C\cap(C+t)|=2^{Z(t)},\qquad R_C(t)=3^n\,2^{Z(t)-2n}.
\]
**LEAN-CHECKED.** For every length and every signed integer residue, Lean checks this ordered difference count and the injectivity of the binary-word encoding modulo the group order. The code compiles in Lean 4.33.1 with the three standard Mathlib axioms. [Formal proof of the difference count](CyclicTernaryDifferenceCounts.lean)

For \(l=i+1\), the digit \(d_i\) vanishes precisely when the distance on the unit circle from \(t/3^l\) to zero is less than \(1/6\). Indeed the total lower balanced digits have absolute value at most \((3^i-1)/2\). From \(R_A(t)\le\rho^{-2}R_C(t)\), every successful \(t\) satisfies
\[
 Z(t)\ge n\log_2(4/3)+2\log_2\rho .
\]
A Haar shift has independent uniform balanced digits and mean \(n/3\) zeros. The gap above \(n/3\) is what the argument detects after adding noise.

**COMPUTED with an exact certificate.** There is an explicit nonnegative trigonometric polynomial \(P\) of degree 16, mean \(39389/100000\), and \(P(u)\ge1\) when \(\|u\|\le1/6\). The script gives the integer coefficients of \(Q\) in \(P(u)=Q(\cos 2\pi u)\) in the Chebyshev basis with denominator \(10^5\). It certifies the majorant at 16,385 rational nodes and fills each interval using \(|T_j'|\le j^2\). It also counts all cyclic shifts in orders \(3,\ldots,3^8\) that are powers of three. [Exact checker](../work/phase18_cyclic_ternary_sifting.py)

There is also a purely analytic majorant with mean \(44/111<2/5\). For the normalized degree-399 Fejér kernel \(F_{400}\), take \(P=(40/37)1_{[-11/60,11/60]}*F_{400}\). For \(|u|\le 1/2\), \(F_{400}(u)\le1/(1600u^2)\) off zero. The integrated tail for \(|u|>1/60\) is at most \(3/40\). Either polynomial works below, discarding initial coordinates whose period is at most its degree. We use the degree-16 one to write out the bounds.

## Recovering the signal after carries

Let \(U,V\) be independent uniform samples from \(C\). The multiplier of the noise \(U-V\) at frequency \(m/3^l\) is
\[
 \lambda_{l,m}=\prod_{j=1}^l \cos^2(\pi m/3^j).
\]
This follows directly from the independent ordinary digits of \(U,V\). For each of the finitely many \(|m|\le16\) the multipliers have a uniform positive lower bound for all \(l\): there is no zero factor as the denominators are odd, and the sum of the tail deficits is finite. Explicitly \(\lambda_{l,m}\ge 3^{-12}/2\). For the first three factors use \(|\cos(\pi m/3^j)|\ge 3^{-j}\), and for the tail use \(\prod(1-a_j)\ge1-\sum a_j\), \(\sin^2 z\le z^2\), and \(\pi^2 16^2\sum_{j\ge4}3^{-2j}<1/2\).

Define \(g_l\) by dividing each Fourier coefficient of \(P\) by \(\lambda_{l,m}\). There are fixed constants \(B,D\ge1\) with \(\|g_l\|_\infty\le B,\ \|g_l'\|_\infty\le D\) for every \(l\). Define
\[
 T(z)=\sum_{l=3}^n g_l(z/3^l).
\]
For fixed \(t\), its expected value at \(z=t+U-V\) is exactly \(\sum_{l=3}^nP(t/3^l)\ge Z(t)-2\). Under Haar \(z\) the mean is \((n-2)\int P\), since the omitted levels are the only ones with \(3^l\le16\).

Changing digit \(j\), starting at zero, of an integer input to \(T\) by at most two has no effect at \(l\le j\). At subsequent levels the sum changes by at most \(D\sum_{l>j}2/3^{l-j}\le D\). This bound remains valid after modular reduction or adding a fixed integer. Under Haar there are \(n\) independent ordinary digits. Under \(z=t+U-V\) there are \(2n\) independent input digits. The bounded-differences inequality therefore gives exponentially small tails for deviations of any fixed positive multiple of \(n\), with constants independent of \(t,n\). Equivalently these inequalities follow by exposing the digits in order and applying the exponential bound for the resulting bounded martingale differences.

For explicit slack, \(\log_2(4/3)>41/100\) since \(3^{100}<2^{159}\). First require \(2\eta/\log 2\le1/400\). For \(n\ge800\) a successful \(t\) then has \(\mathbb E T(t+U-V)\ge(81/200)n\). Put \(E=\{z:T(z)\ge(2/5)n\}\). The two mean gaps are fixed and positive, so for absolute \(c_1,c_2>0\)
\[
 \Pr(t+U-V\notin E)\le e^{-c_1 n}\quad\text{on successful shifts},\qquad
 \Pr_{\rm Haar}(E)\le e^{-c_2 n}.
\]
Now further require \(2\eta<c_1/2\). Conditioning \(U,V\) to belong to \(A\) multiplies the first error by at most \(\rho^{-2}\). With independent uniform \(U_A,V_A\in A\), the success implication still places \(t+U_A-V_A\) in \(E\) with probability at least \(1/2\) for all sufficiently large \(n\).

Let \(h_X\) be the probability density of \(X+U_A\) relative to Haar, and define \(h_Y\) analogously using \(V_A\). Expansion gives \(\|h_X\|_2^2=M_X\) and \(\|h_Y\|_2^2=M_Y\). The density of their difference is at most \(\sqrt{M_XM_Y}\) pointwise by Cauchy–Schwarz. Applied to \(E\) this proves (1) with \(C_0=2\). If the endpoints instead live on integer intervals of diameter at most \((3^n-1)/2\), their self-difference correlations of the unwrapped digit set agree with the modular ones after reduction, since the whole difference set of \(C\) fits in that symmetric interval. A successful unwrapped cross-difference stays successful after reduction, so the same estimate holds with normalization \(3^n\).

**PROVED ON PAPER.** For \(A=C\) the transition in zero-digit fraction is sharp. For any fixed \(\delta>0\), the same proof gives \(\Pr[Z(X-Y)\ge(1/3+\delta)n]\le 2e^{-c_\delta n}\sqrt{M_XM_Y}\) for large \(n\). To make the detector for small \(\delta\), enlarge the indicator interval slightly, convolve with a Fejér kernel of sufficiently high fixed degree, and divide by one minus its tail outside the enlargement; this gives mean below \(1/3+\delta/2\). The finite inverse multipliers and bounded-differences argument are unchanged. Below \(1/3\), independent Haar endpoints have both energies exactly one and the event above any fixed lower fraction has probability tending to one, by the binomial variance bound. No fixed positive separation survives below this threshold.

## A growing-base counterexample at bounded gain

**PROVED ON PAPER.** The behavior changes when the radix grows. For \(n\ge1\) take \(s\ge 20n\), \(b=4s+1\), \(a=2s+1\). Use a cyclic group of order \(27b^n\) with three low ternary digits and \(n\) ordinary base-\(b\) digits above them. The set \(A\) permits \(\{0,1\}\) in each ternary digit and \(D=\{0,\ldots,2s\}\) in the other digits. All pair sums and doubled middles have no carries. Its normalized progression count, diagonal included, is
\[
 (3/4)^3\left(\frac{b((s+1)^2+s^2)}{a^3}\right)^n<1/2 .
\]
This set can contain proper progressions. The inequality measures a global deficit.

Let \(X\) have all low digits zero and all high digits independently uniform on \(\{0,2s\}\). Let \(Y\) be an independent copy shifted by \(27s\sum_{i=0}^{n-1}b^i\). A high digit contributes \(r(j)=b(a-|j|)/a^2\) to \(R_A\) at balanced digit \(j\). This follows from the unique balanced expansion in an odd mixed radix. At a cross-difference each incoming carry is 0 or \(-1\), since the raw differences before that carry are \(-3s,-s,s\). After balancing every high digit has absolute value at most \(s+1\). The low factor is \(27/8\), so every cross-difference has
\[
 R_A(X-Y)\ge(27/8)(1-1/s)^n\ge(27/8)(1-n/s)>3 .
\]
At each self-difference, the two endpoint digits are equal with probability \(1/2\), and otherwise their separation is exactly \(2s\). These differences produce no carries. Both energies are exactly
\[
 (27/8)\left(1+\frac{s}{(2s+1)^2}\right)^n
 \le (27/8)e^{n/(4s)}<6 .
\]
Thus \(\sigma=3\) gives full success and both energies at most \(2\sigma\), for arbitrarily many digits. For example one may choose \(s\) growing exponentially in \(n\) while \(\log(2/\alpha)=\Theta(n)\) and both endpoint log inverse densities are \(O(n^2)\). This example rules out a base-independent extension of (1) to all such boxes. The deficit can already be detected in its three low ternary digits; it leaves open a different, cheaper density increment. The endpoint broadening question on general sets also remains open.

**COMPUTED.** A separate mixed-radix checker verifies the digit factor, cross-difference range, two endpoint energies and the exact progression count with rational arithmetic. [Mixed-radix checker](../work/phase18_growing_base_energy.py)

