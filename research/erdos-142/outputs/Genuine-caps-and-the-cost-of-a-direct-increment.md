# Progression-free sets that require many linear constraints for a density increment

**PROVED ON PAPER.** For arbitrarily large \(h\), an explicit progression-free set in \(\mathbb F_3^{4h}\) first gains a factor \(5/4\) in density on an affine subspace at **exactly codimension \(h-1\)**. Its normalized count of ordered three-term progressions, including the constant ones, is \(1/4\). A separate family in cyclic groups has normalized count tending to \(2/9\); its representatives in an ordinary interval have asymptotically uniform density on every progression of length \(\gg M^{3/4}\log M\) when the ratio of the lengths to this scale tends to infinity. The cardinalities here are on the square-root scale in the ambient group. Neither result gives an extremal bound for \(r_3(N)\). The parabola and exponential graph are classical; the statements below concern the shifted unions and their density increments. [Earlier parabola calculation](One-unsifted-endpoint-in-the-Roth-argument.md) · [Ruzsa's exponential graph](https://matwbn.icm.edu.pl/ksiazki/aa/aa65/aa6537.pdf)

## Exact affine-subspace spectrum

**PROVED ON PAPER.** Let \(p\) be any odd prime, \(Q=p^h\), \(q=Q^2\), \(K=\mathbb F_Q\subset F=\mathbb F_q\), and let \(w\in F^*\) be a nonsquare. Use \(F^2\) as an additive vector space over \(\mathbb F_p\). Set
\[
 A=\{(x,x^2+w e):x\in F,\ e\in\{0,1\}\},\qquad \alpha=|A|/q^2=2/q .
\]
Each element of \(K^*\) is a square in \(F\), since \(Q-1\) divides \((q-1)/2\). If a progression has first coordinates \(x-d,x,x+d\), then \(2d^2=-w(e_0+e_2-2e_1)\). When the parenthesis is nonzero, dividing the right side by \(2\) gives a nonsquare. Hence \(d=0\) and the three tags are equal. The only ordered progressions are the \(|A|\) constant ones. In a group of order \(n\) our normalized count is the ordered count divided by \(n^2\alpha^3\); here it is \(q^2/|A|^2=1/4\).

Write \(\mu_A=1_A/\alpha\) and use normalized Fourier coefficients. For every affine subspace \(V\) of codimension \(r\),
\[
 \frac{|A\cap V|}{\alpha |V|}
 \ \le\ 1+\frac{p^r-1}{Q}.                                      \tag{1}
\]
Indeed the normalized Fourier coefficients of the unshifted graph are \(\mathbb E_x\psi(ux+vx^2)\), with \(\psi\) a fixed nontrivial additive character of \(F\). For \(v=0,\ u\ne0\) this is zero. For \(v\ne0\), expanding the squared magnitude and grouping by the difference of the two variables gives \(1/q\): every nonzero difference leaves a nonconstant linear character in the remaining variable. Averaging the two translated graphs multiplies each coefficient by a factor of absolute value at most one. The \(p^r-1\) nonconstant characters in the annihilator of \(V-V\) give (1) by Fourier inversion. A union of cosets of the same subspace satisfies the same inequality by averaging.

For **every \(0\le r<h\)** equality in (1) is attained. Choose an \(\mathbb F_p\)-linear \(Y\subset F\) of codimension \(r\) containing \(K+\mathbb F_p w\), which has dimension \(h+1\). For \(V=F\times Y\) both graphs have the same count. There are \(2Q-1\) elements \(x\) with \(x^2\in K\), since the \(Q-1\) nonzero elements of \(K\) each have two roots. Each of the other \(Q-1\) additive \(K\)-cosets has the same number of preimages: \(K^*\) acts transitively on the nonzero elements of \(F/K\), and multiplication by any such scalar preserves root counts since it is a square. Counting the remaining roots gives \(Q-1\) per coset. Thus
\[
 \#\{x:x^2\in Y\}=(|Y|/Q)(Q-1)+Q.
\]
Division by \(|Y|\) proves equality. At codimension \(h\), the flat \(F\times K\) has gain \(3/2-1/Q\): the two graphs see the cosets \(K\) and \(K-w\) exactly once each.

For \(p=3,\ h\ge3\), (1) and the exhibited flats put the first \(5/4\)-increment at \(r=h-1\). For \(p\ge5\) and \(Q\ge5\) they put it at \(r=h\). In both cases every fixed increment bounded away from one requires \(\Omega(\log(2/\alpha))\) independent affine constraints.

More generally take tags from any nonempty progression-free \(D\subset K\). The nonsquare argument proves the union is progression-free and its normalized count is \(1/|D|^2\). The same Fourier estimate gives (1), using the revised density \(|D|/q\). Equality in (1) still follows whenever \(Y\) can contain \(K+w\,\mathrm{span}_{\mathbb F_p}(D-D)\), by translating the flat if necessary. For instance \(D=\{0,1\}^h\) in ternary coordinates gives count \(4^{-h}\) and the same subspace upper bound.

## A cyclic example and its ordinary integer representatives

**PROVED ON PAPER.** Take primes \(p\equiv1\bmod120\), of which there are infinitely many by Dirichlet's theorem. Let \(g\) generate \(\mathbb F_p^*\), let \(w\) be a nonsquare, and set \(n=(p-1)/2\), \(M=np\). The Chinese remainder theorem identifies \(\mathbb Z/M\) with \(\mathbb Z/n\times\mathbb F_p\). Put
\[
 A=\{(j,g^{2j}+w e): j\in\mathbb Z/n,\ e\in\{0,1,3\}\}.
\]
These \(3n\) points are distinct. For first coordinates \(j-d,j,j+d\), the unshifted vertical midpoint difference is
\[
  g^{2j}(g^{2d}+g^{-2d}-2)
       =\bigl(g^j(g^d-g^{-d})\bigr)^2.
\]
The square is independent of the integer representatives. Quadratic reciprocity and \(p\equiv1\bmod120\) make \(-1,2,3,5\) squares, hence all nonzero integers of absolute value at most six are squares modulo \(p\). The tag difference \(e_0+e_2-2e_1\) lies in this range or vanishes. Its negative times \(w\) cannot equal the displayed square unless both sides vanish. Then \(g^{2d}=1\) gives \(d=0\bmod n\), and the three tags agree since \(\{0,1,3\}\) has no proper progression. This rules out every nonzero difference, also when an element of order two could have supplied repeated endpoints.

The density is \(\alpha=3/p\), and the normalized count including the diagonal is \(M/|A|^2=2p/(9(p-1))\). All the least nonnegative representatives in \([0,M)\) are progression-free over the integers as well.

Every nontrivial Fourier coefficient of \(\mu_A\) has modulus at most \(\sqrt p/n\). A nontrivial horizontal character with zero vertical frequency has mean zero. For nonzero vertical frequency \(b\), the mean over tags has modulus at most one. The remaining sum before division by \(n\) is
\[
 \sum_{z\in H}\eta(z)\exp(2\pi i b z/p),\qquad H=(\mathbb F_p^*)^2,
\]
where the horizontal character becomes a multiplicative character \(\eta\) of \(H\). Extend \(\eta\) to \(\widetilde\eta\) on \(\mathbb F_p^*\); this is possible since the group is cyclic. With \(\chi\) its quadratic character, the sum is the mean of the full Gauss sums of \(\widetilde\eta\) and \(\widetilde\eta\chi\). Each has modulus \(\sqrt p\) for a nontrivial character and modulus \(1\) for the trivial character. For the former identity, expand the squared sum and set \(x=uy\): summing the additive character in \(y\ne0\) gives \(p-1\) for \(u=1\) and \(-1\) otherwise, hence the squared modulus is \(p\).

Here is a uniform direct-increment test. Write \(\|1_E\|_{\rm W}=\sum_\xi|\widehat{1_E}(\xi)|\) with normalized Fourier coefficients and \(K_M=2+\log M\). For every nonempty \(E\subseteq\mathbb Z/M\),
\[
 \left|\frac{|A\cap E|}{\alpha |E|}-1\right|
 \le \frac{\sqrt p}{n}\frac{M}{|E|}\|1_E\|_{\rm W}.              \tag{2}
\]
For **every** ordinary arithmetic progression \(E\subset[0,M)\) of length \(H\), \(\|1_E\|_{\rm W}\le K_M\). To see this, restrict to the cyclic subgroup generated by the step. Within it, after translation and a choice of generator, \(E\) is an interval in a cycle of size \(m'\), with \(H\le m'\) since all terms are distinct. The normalized Fourier \(\ell^1\) norm of zero extension from a subgroup is unchanged: each subgroup character has the subgroup index many extensions and each coefficient gains the reciprocal of that index. The geometric sum bounding the interval's coefficient at \(k\ne0\) is at most \(1/(2\min(k,m'-k))\), and its constant coefficient is at most one. Summing gives \(2+\log m'\le K_M\). Thus (2) gives relative error \(O(M^{3/4}\log M/H)\) simultaneously on all such progressions, including steps with a common divisor with \(M\).

For a translate of a rank-\(r\) Bohr set of chord radius \(0<\rho\le2\), one has \(\|1_E\|_{\rm W}\le K_M^r\). Each character constraint is an interval in its cyclic image pulled back to the group, preserving its Fourier \(\ell^1\) norm. The product costs at most the product of these norms by convolution of Fourier coefficients. Also \(|E|/M\ge(\rho/9)^r\): partition each angle circle into \(\lceil 2\pi/\rho\rceil\) equal arcs, take the largest occupied cell in the \(r\)-fold partition, and subtract one point of that cell. The differences satisfy all the chord constraints. Substituting in (2), a gain of at least \(1+\varepsilon\) forces
\[
 r\log(9K_M/\rho)\ \ge\ \log(\varepsilon n/\sqrt p).
\]
In particular, for fixed positive \(\varepsilon\) and radius at least an inverse polynomial in \(L=\log(2/\alpha)\), this implies \(r=\Omega(L/\log L)\). The bound permits the frequencies, the translate, and the progression step to depend on the whole set. The example has \(|A|\asymp\sqrt M\), far below known integer constructions at large \(M\).

**COMPUTED.** The checker counts ordered progressions in the field examples for \(q=81,729,625\), verifies each exhibited flat and independently enumerates all affine hyperplanes for \(q=81\). It counts every ordered progression in both the cyclic and ordinary-integer versions at \(p=241,601\). Run \(\texttt{python work/phase18_genuine_cap_increment.py}\) from the repository root. [Exact checker](../work/phase18_genuine_cap_increment.py)
