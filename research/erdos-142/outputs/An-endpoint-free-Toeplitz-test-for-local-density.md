# An endpoint-free Fourier test for a local density increment

**PROVED ON PAPER.** One positive quadratic test can be converted into a density increment even when its characters satisfy arbitrary additive relations. The number of new Bohr frequencies is controlled by the squared Fourier \(\ell^1\)-norm of the test polynomial divided by its local mean square. The test can use far more distinct characters than this ratio. The result below applies to actual sets. Its missing hypothesis in Roth's problem is identified in the final section.

## A local comparison of two matrices

Let \(G\) be a finite abelian group. Write \(\mathbb E_D\) for uniform expectation on a nonempty set \(D\), and \(\mu_D=1_D/\mu(D)\) for its probability density relative to normalized Haar measure. Let \(A\subset B\), with \(A\) nonempty, and \(B=B(\Gamma,\rho)\) a regular Bohr set of radius \(0<\rho\le2\). Write \(d=\max(1,|\Gamma|)\). For \(0<\delta\le1\) take \(\tau=\delta/(10000d)\) and \(B^+=B(\Gamma,(1+\tau)\rho)\). Regularity gives \(|B^+|/|B|\le1+\delta/100\). The same proof works for \(B=B^+=G\) with no old frequencies. [Bohr sets and regularity, Appendix A](https://arxiv.org/html/2603.27045v3#A1)

Suppose a finite complex trigonometric polynomial \(p=\sum_\chi v_\chi\chi\) satisfies

\[
 D=\mathbb E_{B^+}|p|^2>0,\qquad \mathbb E_A |p|^2\ge(1+\delta)D,\qquad
 K=\frac{(\sum_\chi|v_\chi|)^2}{D}.
\]

Then \(K\ge1\), and there is a translate of a regular Bohr set \(V\) on which \(A\) has density greater than \((1+\delta/8)|A|/|B|\). Its rank is at most \(|\Gamma|+\lceil8K\rceil\) and its radius is at least

\[
 \frac12\min\left\{\tau\rho,\frac{\delta}{64K}\right\}.
\]

For any selected dictionary of characters, the matrix \(M_D(\chi,\psi)=\mathbb E_D\overline{\chi}\psi\) is positive semidefinite, with entries depending only on the frequency difference. The hypotheses above are a generalized Rayleigh quotient test for the matrices \(M_A,M_{B^+}\). One can choose the coefficient vector after seeing the set.

**Proof.** Put \(S=\sum|v_\chi|\). Pick \(r=\lceil8K\rceil\) independent characters with probabilities \(|v_\chi|/S\). Each picked character receives its original complex phase and coefficient magnitude \(S/r\). Let \(q\) be their sum, aggregating repeats. For each fixed \(x\), the diagonal and off-diagonal sample pairs give the exact identity

\[
 \mathbb E_{\mathrm{sample}} |q(x)|^2=(1-1/r)|p(x)|^2+S^2/r.
\]

It follows that the expected value of
\(\mathbb E_A|q|^2-(1+\delta/2)\mathbb E_{B^+}|q|^2\) is at least
\(\frac{\delta}{2}[(1-1/r)D-S^2/r]\ge3\delta D/8\).
Fix a sample attaining at least this surplus. Its Fourier \(\ell^1\)-norm is at most \(S\).

Impose the selected characters and the old ones at the smaller radius in the display above, before its factor \(1/2\). Regularize within a factor two. For every \(y\in V\), \(B+y\subset B^+\) and \(||q(x+y)|^2-|q(x)|^2|\le2S^2\delta/(64K)=\delta D/32\) at every \(x\). If every translate of \(V\) had density at most \((1+\delta/8)|A|/|B|\), the distribution of \(x+y\) for uniform \(x\in A,y\in V\) would have probability density at most \((1+\delta/8)/\mu(B)\) and support in \(B^+\). Consequently

\[
 \mathbb E_A |q|^2
 \le (1+\delta/8)(1+\delta/100)\mathbb E_{B^+}|q|^2+\delta D/32.
\]

This contradicts the selected surplus for \(0<\delta\le1\). Intersecting with a translate and recentering preserves progression-freeness.

## A constant-radius improvement in the whole group

**PROVED ON PAPER.** When \(B=G\), one can use radius at least \(c\sqrt{\delta}\), independently of \(K\). Indeed the selected \(q\) has Rayleigh quotient greater than \(1+\delta/2\). In the selected dictionary take a unit top eigenvector \(v\) of \(M_A\), of eigenvalue \(\lambda>1+\delta/2\). For a translation \(y\), the character coefficients are multiplied by a diagonal unitary matrix \(U_y\). If every selected character differs from one by at most \(\sqrt{\delta}/4\) on \(V\), then

\[
 \Re\langle v,U_yv\rangle\ge1-\delta/32,\qquad
 (U_yv)^*M_A(U_yv)\ge\lambda|\langle v,U_yv\rangle|^2>1+\delta/4.
\]

The first inequality uses \(1-\Re z=|1-z|^2/2\) on the unit circle. The second uses positivity on the orthogonal complement of \(v\). The polynomial with coefficient vector \(v\) has Haar mean square one by orthogonality. Averaging in \(y\) therefore forces a translate with relative density greater than \(1+\delta/4\). Regularization loses at most a factor two in radius. The argument also applies at constant radius to any translate of a subgroup after passing to that subgroup as the ambient group.

## A criterion expressed in the original midpoint function

**PROVED ON PAPER.** Let \(T\) be a complex trigonometric polynomial, let \(z=T-\mathbb E_{B^+}T\), and put \(\Delta=-\Re\mathbb E_A z>0\). Suppose

\[
 \mathbb E_{B^+}|z|^2\le C\Delta^2,\qquad
 \sum_\chi|\widehat z(\chi)|\le W\Delta .
\]

Taking \(C\ge1\), the polynomial \(p=1-z/(C\Delta)\) has
\(\mathbb E_A|p|^2\ge(1+1/C)^2\) by Jensen, while
\(1\le\mathbb E_{B^+}|p|^2\le1+1/C\). The theorem gives a relative gain of \(1+1/(8C)\) with \(O((1+W/C)^2)\) additional frequencies. The hypotheses quantify the fluctuation and Fourier norm of a test of the original set, without a pair of sifted endpoints.

For odd \(|G|\) one may take \(T(x)=(\mu_A*\mu_A)(2x)\), or a partial Fourier sum thereof. The actual progression density divided by \(\mu(A)^3\) is \(\mathbb E_A T\). For a progression-free set this is \(1/(|G|\mu(A)^2)\). The full midpoint function has Haar mean one, Fourier \(\ell^1\)-norm \(1/\mu(A)\), and Haar variance \(\sum_{\chi\ne0}|\widehat{\mu_A}(\chi)|^4\). Thus the mere absence of progressions gives the gap, but the full Fourier norm can be exponential in \(\log(1/\mu(A))\). On a local Bohr set the gap is measured against \(B^+\) and must also be checked. A successful use would require an economical polynomial with a sufficiently large local Rayleigh quotient, or a proof that an alternative restriction works when all such tests fail.

**PROVED ON PAPER.** The distinction between local and global tests is necessary even close to the extremal logarithmic size. If every nontrivial Fourier coefficient of \(\mu_A\) has magnitude at most \(\epsilon\), then for every polynomial \(p\)
\[
 |\mathbb E_A|p|^2-\mathbb E_G|p|^2|
 \le \epsilon\left((\textstyle\sum_\chi|v_\chi|)^2-\textstyle\sum_\chi|v_\chi|^2\right).
\]
This is the off-diagonal expansion of the matrix. For a global relative gain \(\delta\), it forces \(K\ge1+\delta/\epsilon\). The existing construction of cyclic caps with the same leading logarithmic size as an integer maximizer makes \(\epsilon\) smaller than every fixed inverse power of \(\log |G|\). Thus the global test cannot always have fixed gain and polynomial \(K\) in \(\log(1/\mu(A))\). This calculation does not bound tests after a change of local reference measure. [Near-extremal caps with uniform Fourier coefficients](Near-extremal-caps-with-uniform-Bohr-densities.md)

## Collective correlations can matter even on an actual cap

**PROVED ON PAPER.** Fix \(r\ge2\), put \(G_0=\mathbb F_3^r\), and let \(\chi_j(x)=\exp(2\pi i x_j/3)\). On the first \(r\) frequencies consider the probability density \(f=r^{-1}|\sum_j\chi_j|^2\). Its nonzero Fourier coefficients away from the trivial character are exactly \(1/r\) at the \(r(r-1)\) distinct differences \(e_i-e_j\). Its matrix on the \(r\) generators has diagonal one and every off-diagonal entry \(1/r\), hence top eigenvalue \(2-1/r\). Any \(O(r)\) single low-frequency powers \(|\widehat f(\chi)|^2\) together have mass \(O(1/r)\).

This exact marginal also occurs on an actual finite cap. The numbers \(m_x=|\sum_j\chi_j(x)|^2\) are nonnegative integers, since an Eisenstein integer has integer squared modulus. Their sum is \(r|G_0|\). In \(\mathbb F_3^n\) choose a cap containing this many points, for example a subset of \(\{0,1\}^n\) for large \(n\). Assign distinct high labels to all \(m_x\) copies of all \(x\) and use the resulting points in \(G_0\times\mathbb F_3^n\). A progression must be constant in its high label, which identifies the full point. The low marginal is exactly \(f\). This separates the quadratic matrix test from a test summing equally many individual Fourier powers in the indicated low directions. Other high-coordinate increments can exist, and no bound on unrestricted \(r_3(N)\) follows from this example.
