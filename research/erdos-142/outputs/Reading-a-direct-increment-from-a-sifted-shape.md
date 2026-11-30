# Reading a direct density increment from a sifted correlation

**PROVED ON PAPER.** A particular correlation on a prime cycle has a high peak that costs order \(m^3\) frequencies to preserve at constant radius. Its shape already forces a density increment in the original set on a translate with only \(O(m)\) frequencies and constant radius. The implication below applies to **every** pair of densities producing that shape up to uniform error tending to zero. The construction of the pair and any preselected increment region play no role. [Prime-cycle cap and its sifted correlation](A-prime-cyclic-cap-with-an-expensive-sifted-correlation.md)

## Theorem

Put \(d=m^3\), let \(m\) tend to infinity through the integers, fix the radix \(b=128\), and take any prime \(P>b^{d+1}\). Write \(e(t)=\exp(2\pi i t)\) and use normalized counting measure on \(G=\mathbb Z/P\). For any probability densities \(f,g\) on \(G\), put
\[
 R_f(t)=\mathbb E_x f(x)f(x+t),\qquad H=R_f*R_g,\qquad
 \widehat f(\gamma)=\mathbb E_x f(x)e(-\gamma x/P).
\]
Writing \(\phi(u)=e(u)+e(-u)+e(2u)+e(-2u)\), define
\[
 \tau=1/(4d),\quad H_*(x)=\prod_{j=0}^{d-1}(1+\tau\phi(b^jx/P)),
 \quad \Delta=\|H-H_*\|_\infty .
\]
Suppose \(\Delta=o(1)\) and \(\mathbb E g\log g\le C m^2\) for a fixed \(C\), using \(0\log0=0\). Then for all sufficiently large \(m\) the following hold.

1. The correlation's Fourier masses at the \(4d\) individual model frequencies obey
   \[
   \sum_{\gamma\in\{\pm b^j,\pm2b^j:0\le j<d\}}
        \left||\widehat f(\gamma)|^2|\widehat g(\gamma)|^2-\tau\right|
      =O(\sqrt{\Delta}).
   \]
   In particular, at least \(d/2\) indices \(j\) have **both** \(|\widehat f(b^j)|\ge c_C/m\) and \(|\widehat f(2b^j)|\ge c_C/m\).
2. Some \(J\subseteq\{0,\dots,d-1\}\) with \(|J|=O_C(m)\) works for every angular radius \(R_*\in[1/16,1/7]\). For each such radius there is a \(y\in G\) such that
   \[
      \mathbb E_{x\in y+B_J(R_*)} f(x)\ \ge\ 3/2,\qquad
      B_J(R_*)=\{x:\|b^jx/P\|_{\mathbb R/\mathbb Z}\le R_*
                              \text{ for every } j\in J\}.
   \]
   The box has Haar mass \((1+o(1))(2R_*)^{|J|}\), uniformly on this interval. A radius in the interval can be chosen regular in the usual chord-radius convention. In particular the region contains at least \(P\exp[-O_C(m)]\) points.

For \(f=1_A/\alpha\) and \(g=1_B/\beta\), the hypothesis on \(g\) is \(\log(1/\beta)\le Cm^2\), and the second assertion gives actual density of \(A\) at least \(3\alpha/2\). The theorem needs no assumption about progressions in \(A\).

## Recovering Fourier mass despite a slowly vanishing error

Set \(M_\gamma=\widehat H(\gamma)=|\widehat f(\gamma)|^2|\widehat g(\gamma)|^2\). These numbers are nonnegative, symmetric, and sum to \(H(0)\le e+\Delta\), with \(M_0=1\). Every radix word with digits in \(\{0,\pm1,\pm2\}\) has distinct image modulo \(P\). Indeed, subtract two words. The difference has absolute value at most \(4(b^d-1)/(b-1)<P\). If it vanishes as an integer, successive reduction modulo \(b\) makes every digit difference zero.

For each \(j\) choose an arbitrary symmetric subset \(S_j\subseteq\{-2,-1,1,2\}\), including the empty set as a possibility. For \(0<\lambda\le1/8\) form the real test
\[
 Q(x)=\prod_{j<d}\Big(1+\lambda\sum_{s\in S_j}e(sb^jx/P)\Big).
\]
Each factor is positive. Uniqueness of radix words gives \(\mathbb E Q=1\). A word using \(k\) selected coordinates has Fourier weight \(\lambda^k\) in \(Q\) and \(\tau^k\) in \(H_*\). Consequently, for \(S=\bigcup_j b^j S_j\),
\[
\begin{aligned}
 \mathbb E H_* Q
   &=\prod_j(1+\lambda\tau |S_j|)
     =1+\lambda\tau |S|+O(\lambda^2),\\
 \mathbb E H Q
   &=1+\lambda\sum_{\gamma\in S} M_\gamma+E,\qquad
     0\le E\le\lambda^2(H(0)-1).
\end{aligned}
\]
The first remainder is uniform since \(\tau |S|\le1\). For the second, all higher words are distinct and their \(M_\gamma\) are nonnegative. The difference between the two tests is at most \(\Delta\) since \(Q\) is a probability density. Thus
\[
  \left|\sum_{\gamma\in S}(M_\gamma-\tau)\right|
     \ll \lambda+\Delta/\lambda
\]
uniformly over the choices. Take \(\lambda=\sqrt\Delta\) for sufficiently small positive \(\Delta\), or send \(\lambda\) to zero if \(\Delta=0\). The positive and negative parts of \(M_\gamma-\tau\) each occupy a symmetric subset, so two applications give the stated sum of absolute errors. This selection step allows errors much larger than the individual target weight \(1/(4d)\).

## Passing from the correlation to the first input

For a dissociated family \(D\) of characters, \(\sum_{\gamma\in D}|\widehat g(\gamma)|^2\le4\mathbb E g\log g\). Here dissociation means that no nonempty signed sum of distinct members is zero. To see the estimate, write \(u_\gamma=|\widehat g(\gamma)|\) and choose real parts \(z_\gamma(x)\) of phased characters so that \(\mathbb E g z_\gamma=u_\gamma\). The product \(\prod_D(1+u_\gamma z_\gamma/2)\) has Haar mean one. The entropy inequality tested against its logarithm and \(\log(1+x)\ge x-x^2\) for \(|x|\le1/2\) give \(\mathbb E g\log g\ge\sum_D u_\gamma^2/4\).

Apply this separately to \(\{b^j\}\) and \(\{2b^j\}\), both dissociated by the radix bound. Their combined squared mass is at most \(8Cm^2\). Put \(K=128(C+1)\). The number of \(j\) for which either squared coefficient of \(g\) exceeds \(K/m\) is at most \(d/16\). Meanwhile, the first conclusion shows that only \(o(d)\) indices have \(M_{b^j}<1/(8d)\) or \(M_{2b^j}<1/(8d)\), since every bad index costs at least \(1/(8d)\) in that sum. On the common good set, division gives both claimed biases with \(c_C=(8K)^{-1/2}\).

## Selecting a short product of biased frequencies

Let \(q=\lceil4\log_b m\rceil+3\). Remove the final \(2q\) indices and take a residue class modulo \(q\) that contains the largest number \(n\) of remaining good indices. Their set \(D\) has \(n\gg d/q\), and consecutive indices in it are separated by at least \(q\). For \(j\in D\), pick \(|z_j|=1\) so that \(\mathbb E f\operatorname{Re}(z_j e(b^jx/P))\ge a=c_C/m\). Put
\[
 h_j(x)=1+\tfrac14\operatorname{Re}(z_j e(b^jx/P)),\quad
 \bar h=n^{-1}\sum_{j\in D}h_j,\quad k=\lceil 12/a\rceil.
\]
Sample \(k\) indices independently and uniformly from \(D\). The expectation of the product at \(x\) is \(\bar h(x)^k\). Keeping only distinct tuples loses at most a fraction \(O(k^2/n)=o(1)\) **at every \(x\)**. Indeed the product-weighted sampling law has independent indices with probabilities \(h_j(x)/(n\bar h(x))\le5/(3n)\), so a union bound controls all collisions. Jensen's inequality under the probability \(f\) gives \(\mathbb E f\bar h^k\ge(1+a/4)^k\). Since this last expression tends to \(e^3\), a distinct \(k\)-set \(J\subseteq D\) satisfies
\[
                       \mathbb E f\prod_{j\in J}h_j\ge2.             \tag{1}
\]
The same \(J\) will serve at all the radii in the theorem.

## Replacing the phase centers by one prime-cycle translate

Write \(\epsilon=b^{-q}\). For \(j\in J\) the digits at positions \(j+1,\ldots,j+q\) in a base-\(b\) expansion of \(x/P\) determine the first \(q\) digits of \(\{b^jx/P\}\). These blocks are disjoint, with last digit \(\ell=\max J+q\le d-q\). Use half-open cells for all finite digit partitions.

For arbitrary centers \(\theta_j\) in the circle, the intersection of the constraints \(\|b^jx/P-\theta_j\|\le R\) has Haar mass between
\[
  (1-b^\ell/P)(2R-2\epsilon)^k
  \quad\hbox{and}\quad
  (1+b^\ell/P)(2R+2\epsilon)^k                                 \tag{2}
\]
for \(R\) near the theorem's interval. For continuous \(x/P\), round each arc from inside or outside by its full or intersecting \(q\)-digit bins. Each marginal length changes by at most \(2\epsilon\), and the disjoint digit blocks make the rounded constraints independent. Each resulting event is a union of full cells of length \(b^{-\ell}\). Each such cell contains either \(\lfloor P/b^\ell\rfloor\) or \(\lceil P/b^\ell\rceil\) points of the prime grid, which gives (2) even when the intersection has exponentially small mass. An arc endpoint exactly on a bin boundary causes no problem for the outer bound if the intersecting bin containing that endpoint is included.

For any assigned centers \(\theta_j\) there is also a **single** \(y\in G\) for which \(\|b^j y/P-\theta_j\|\le\epsilon\) for every \(j\in J\). Prescribe the \(q\) digits of the bin containing each individual center. The disjoint prescriptions extend to an \(\ell\)-digit word, and its interval contains a grid point since \(P>b^\ell\).

Fix \(R_*\in[1/16,1/7]\), and use \(R=R_*-2\epsilon>0\). For circle Haar measure let \(K_R(u)=1_{\{\|u\|\le R\}}/(2R)\) and let \(s_R=\sin(2\pi R)/(2\pi R)\). Choose each phase center independently with density
\[
  1+(4s_R)^{-1}\operatorname{Re}(z_j e(\theta)).
\]
This is positive for the entire stated radius range. The elementary integral of \(e(\theta)\) over an arc shows
\(\mathbb E_{\theta_j} K_R(u-\theta_j)=1+\tfrac14\operatorname{Re}(z_j e(u))\).
Multiply these identities and apply (1). Some choices of centers have
\[
  \mathbb E_x f(x)\,1_{\{\|b^j x/P-\theta_j\|\le R\ \forall j\in J\}}
       \ge 2(2R)^k.
\]
Choose \(y\) matching those centers as above. Their box lies inside \(y+B_J(R_*)\). Formula (2) and \(k\epsilon=o(1)\) give the mass of that translate as \((1+o(1))(2R_*)^k=(1+o(1))(2R)^k\). Division proves the claimed uniform gain \(3/2\) for large \(m\).

For regularity in the chord convention, begin with chord radius \(4/5\) and apply the usual half-scale regularization lemma to the fixed family \(J\). The chosen regular chord radius lies in \([2/5,4/5]\); its angular radius is \(\arcsin(\rho/2)/\pi\in[1/16,1/7]\). The proof just given applies to this radius. [Raghavan, Definitions A.1–A.2 and Lemma A.3](https://arxiv.org/html/2603.27045v3#A1)

## Scope

The uniform approximation and the entropy bound concern the specified pair \(f,g\). The test recovers the first input's biases from that approximation and then uses the spacing of the model frequencies to translate many phase centers at once. Sifting success, a large value at zero, or a volume bound for the upper level sets of \(H\) alone supplies no such approximation in this proof. Applying the conclusion in an iteration for general integer progression-free sets still requires additional input. [Related increment for general dissociated frequencies](Direct-density-increments-from-dissociated-bias.md)
