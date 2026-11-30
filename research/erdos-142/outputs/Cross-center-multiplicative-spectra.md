# Which multiplicative signals can be shared across centers?

**PROVED ON PAPER.** Let \(A\subset\mathbb F_p\) contain \(n\ge2\) sites and no nonconstant three-term progression, where \(p\ge5\) is prime. A common list of multiplicative characters needs order \(n\) entries to capture a fixed fraction of the odd Fourier energy at a fixed fraction of occupied centers. If a fixed \(k\)-dimensional space of arbitrary linear combinations captures the same energy, it gives an actual density increment for \(A\) on a translate of a regular additive Bohr set of rank at most \(k\) and fixed positive radius. Both statements hold without bounds on affine intersections.

Write \(g=p-1,\ \alpha=n/p\), and extend every multiplicative character by zero at zero. For odd characters \(\chi\), those satisfying \(\chi(-1)=-1\), define
\[
 V_\chi(y)=\sum_{a\in A}\chi(a-y),\qquad
 V(y)=(V_\chi(y))_{\chi\ {\rm odd}}.
\]
For every \(y\in A\), the differences \((A-y)\setminus\{0\}\) contain no pair \(t,-t\). Multiplicative character orthogonality gives \(\|V(y)\|_2^2=g(n-1)/2\). In fact, for any \(y,z\),
\[
 \langle V(y),V(z)\rangle
 =\frac g2\bigl(|A\cap(A+y-z)|-|\{(a,b)\in A^2:a+b=y+z\}|\bigr).
\]
For nonzero differences, the odd-character kernel is \(g/2\) times the indicator of equality minus the indicator of negation. Terms with both differences zero cancel in the displayed difference of counts. Also \(\sum_{y\in A}V(y)=0\), by interchanging the two sites in each term.

## A shared list of labels

**PROVED ON PAPER.** For every fixed nontrivial multiplicative character, including each odd one,
\[
 \sum_{y\in\mathbb F_p}|V_\chi(y)|^2=n(p-n).
\]
Indeed the sum over \(y\) of \(\chi(a-y)\overline{\chi(b-y)}\) is \(p-1\) for \(a=b\). For \(a\ne b\), the fraction \((a-y)/(b-y)\) runs once through the field with 1 omitted as \(y\ne b\) varies, giving sum \(-1\). Thus any fixed list \(D\) of odd labels satisfies
\[
 \frac1n\sum_{y\in A}\frac{\sum_{\chi\in D}|V_\chi(y)|^2}{\|V(y)\|_2^2}
 \le \frac{2(p-n)|D|}{(p-1)(n-1)}.
\]
If \(D\) captures at least a fraction \(\eta\) at each of at least \(\lambda n\) centers, it follows that
\[
 |D|\ge\frac{\lambda\eta(p-1)(n-1)}{2(p-n)}.
\]
The same proof works for fractional weights in \([0,1]\), with the weight sum in place of \(|D|\). If each center chooses among at most \(2^b\) lists of at most \(s\) labels each, their union gives the same lower bound for \(2^bs\). The previous one-center sector estimate puts at least one third of the total odd mass where \(\operatorname{Re}\chi(2)\le1/2\). Capturing fraction \(\eta\) of that sector at fraction \(\lambda\) of the centers gives the displayed lower bound divided by three. [Rooted sector estimate](Reflection-deficits-and-centered-multiplicative-spectra.md)

## A shared subspace gives an additive density increment

**PROVED ON PAPER.** Let \(W\) be an arbitrary fixed \(k\)-dimensional complex linear subspace of the odd-character coefficient space and let \(\Pi_W\) be its orthogonal projection. Put
\[
 \delta=\frac1n\sum_{y\in A}\frac{\|\Pi_WV(y)\|_2^2}{\|V(y)\|_2^2}.
\]
In particular \(\delta\ge\lambda\eta\) under the same fractional coverage condition as above. Choose one representative of every nonzero additive frequency pair \(\{\xi,-\xi\}\), and order them by decreasing \(a_\xi=|\sum_{x\in A}e^{2\pi i\xi x/p}|/n\). Then
\[
 \sum_{j=1}^k a_{\xi_j}^2\ \ge\ \frac{\delta(n-1)}{2n}.
 \tag{1}
\]
Consequently \(k\ge\delta(n-1)/(2n\max_{\xi\ne0}a_\xi^2)\). More importantly, on some translate of a regular Bohr set with these \(k\) frequencies and chord radius between \(1/2\) and 1, the density of \(A\) is at least
\[
 \alpha\left(1+\frac{\delta(n-1)}{4n}\right).
\]

To verify (1), use counting inner products on functions of the sites. The odd multiplicative characters, divided by \(\sqrt g\), are an orthonormal basis of the space of functions \(h:\mathbb F_p\to\mathbb C\) with \(h(-x)=-h(x)\). Consider \(Lh(y)=\sum_{a\in A}h(a-y)\). Write \(z_\xi=\sum_{a\in A}e^{2\pi i\xi a/p}\), and use the unnormalized additive Fourier transform with the positive exponential. Then \(\widehat{Lh}(\xi)=z_\xi\widehat h(-\xi)\). In particular,
\[
 \widehat{V_\chi}(\xi)=z_\xi\,\overline{\chi(-\xi)}\,\tau(\chi)
 \quad(\xi\ne0),\qquad
 \tau(\chi)=\sum_x\chi(x)e^{2\pi ix/p}.
\]
All the fields \(V_\chi\) therefore share the same additive Fourier magnitudes for nontrivial \(\chi\), since \(|\tau(\chi)|=\sqrt p\). This last identity follows from additive Plancherel on \(\chi\): its zero coefficient vanishes, its other \(p-1\) coefficients have the same modulus, and its squared counting norm is \(p-1\).

On the odd physical space, the squared singular values of \(L\) are exactly \(|z_\xi|^2\), one per pair \(\{\xi,-\xi\}\). Indeed \(\widehat h\) is odd, and the two frequencies in each pair have equal \(|z_\xi|\). An orthonormal basis of \(W\) synthesizes \(k\) mutually orthogonal physical functions of norm \(\sqrt g\), using the conjugate of each coefficient so that their images evaluate the coordinates of the projection. By additive Plancherel and Bessel's inequality, their total squared image norm is at most \(g\sum_{j\le k}|z_{\xi_j}|^2\): the weights assigned to the singular directions after dividing by \(g\) are each at most one and sum to \(k\). Restriction of this nonnegative sum to the occupied centers can only decrease it. Its restricted value is \(\delta ng(n-1)/2\), giving (1).

Finally write \(f=1_A/\alpha\). At any chord radius \(0<r\le1\), the symmetric Bohr set \(B\) for the selected frequencies has \(\widehat{\mu_B}(\pm\xi_j)\ge 1-r^2/2\ge1/2\), with \(\mu_B\) its uniform probability density relative to Haar. Parseval, counting both signs in (1), gives \(\|f*\mu_B\|_2^2\ge 1+\delta(n-1)/(4n)\). This nonnegative function has mean one, so its maximum is at least its squared \(L^2\) norm. The inequality works at every such radius; Bohr regularization supplies a regular one in \([1/2,1]\). [Raghavan, Lemma A.3](https://arxiv.org/html/2603.27045v3#A1)

The open step is establishing a shared subspace of sufficiently small dimension for general progression-free sets or obtaining another increment when their occupied-center signals are dispersed. These identities give neither a general rank bound of that kind nor an exponent for \(r_3(N)\).
