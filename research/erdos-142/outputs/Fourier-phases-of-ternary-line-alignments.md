# Which ternary Fourier phases detect an ordinary progression?

**PROVED ON PAPER.** Suppose \(A\subset[0,3^n)\) is an ordinary integer cap. Fix \(k\ge2\) ternary digit positions \(J\). Within fibres obtained by fixing the other digits, select any nonempty family of disjoint \(\mathbb F_3\)-lines in \(A\). Let \(F(t)\) count how many selected lines become coordinatewise ordinary progressions after adding \(t\in\mathbb F_3^J\) to the chosen digits without carry. There is a frequency \(\xi\) using at least two digits with

$$\operatorname{Re}\widehat F(\xi)\le-\frac{\mathbb E F}{3^k-1-2k}.$$

For a maximal disjoint family, \(\mathbb EF\ge3^{-k}(|A|-3^{n-k}C_k)\), where \(C_k\) is the vector-space cap number. On explicit ordinary caps the whole obstruction can occupy a single pair of conjugate frequencies using **all** \(k\) digits, or can spread almost evenly over exponentially many frequencies. [Disjoint-line packing bound](Carryless-shifts-of-integer-caps.md)

## Exact coefficients

**PROVED ON PAPER.** Write a selected line as \(a+\langle d\rangle\), \(I=\operatorname{supp}d\), \(h=|I|\), and \(\omega=\exp(2\pi i/3)\). The same site is the middle digit \(1\) at every position in \(I\) precisely when \(t_I\in(\mathbf1-a_I)+\langle d_I\rangle\). With the transform \(\widehat f(\xi)=3^{-k}\sum_t f(t)\omega^{-\xi\cdot t}\), its contribution is

$$3^{1-h}\,\omega^{-\xi_I\cdot(\mathbf1-a_I)}
  \,1_{\operatorname{supp}\xi\subseteq I}\,1_{\xi\cdot d=0}.$$

The unrestricted digits eliminate frequencies outside \(I\). Summing the three points of the affine line in the active digits gives the remaining factor. This coefficient is independent of the choice of representative \(a\). A frequency supported on one active digit cannot annihilate \(d\). Thus the one-digit coefficients vanish. At the identity shift \(F(0)=0\) because a coordinatewise progression is an ordinary integer progression. Fourier inversion gives \(\sum_{\xi\ne0}\operatorname{Re}\widehat F(\xi)=-\mathbb EF\), and there are only \(3^k-1-2k\) possible nonzero terms. One may replace the denominator by the actual number of nonzero frequencies.

## A test with only two digits per line

**PROVED ON PAPER.** For a single line define its preferred index at digit \(i\in I\) by \((1-a_i)/d_i\). Since the line is unaligned at zero, choose two digits with different preferred indices. Let \(P_\ell(t)\) indicate that these two indices agree after shifting. It is the indicator of a nonzero coset of a hyperplane involving exactly those two digits. In particular \(P_\ell(0)=0\), \(\mathbb E P_\ell=1/3\), and the only nonconstant Fourier modes are the two multiples of \(d_j e_i-d_i e_j\).

For \(S\) selected lines, \(P=\sum P_\ell\) has a weight-two frequency with
$$\operatorname{Re}\widehat P(\xi)\le-\frac{S}{12\binom k2}.$$
Indeed the mean \(S/3\) is canceled among at most \(4\binom k2\) weight-two frequencies. The test depends on the lines and the chosen pairs. It gives \(F(t)\le P(t)\); pair agreement alone does not imply alignment in all active coordinates.

## Realizing responses on ordinary integer caps

**PROVED ON PAPER.** For a full-support \(d\in\mathbb F_3^k\), set \(H=\langle d\rangle\). Every union \(V\) of cosets of \(H\) disjoint from \(H\) occurs **exactly** as an integer progression-count response \(F=1_V\). For each coset \(u+H\) of \(V\), place the three low-digit words \(\mathbf1-u+H\) in their own block with base point \(3^{k+1}c_u\). Choose distinct high labels \(c_u\) in an ordinary integer cap, for example distinct powers of two. Each selected triple is a vector-space line, and any ordinary midpoint equation among its three points must hold digit by digit. Indeed each digit residual is \(0\) or \(\pm3\); its highest nonzero term outweighs the sum below it. The low triple becomes an ordinary progression exactly on shifts in \(u+H\).

An ordinary midpoint equation among arbitrary encoded sites reduces first to an equation in the high labels: the low-digit discrepancy has magnitude less than \(2\cdot3^k<3^{k+1}\). All three labels must therefore agree. Thus at shift zero the encoded set is an actual cap. At every shift of the chosen \(k\) digits all ordinary progressions are accounted for by \(F\), counting an unordered three-point progression once.

* Take \(d=(1,\ldots,1)\) and a full-support \(\xi\perp d\). Such a \(\xi\) exists for every \(k\ge2\), by concatenating blocks \((1,-1)\) and \((1,1,1)\). For \(V=\{t:\xi\cdot t=1\}\), every marginal on a proper subset of the digits is constant. The two nonconstant Fourier modes are \(\pm\xi\).
* Take \(V=\mathbb F_3^k\setminus H\). Its mean is \(1-3^{1-k}\), and every nonzero coefficient on \(H^\perp\) is \(-3^{1-k}\). All other coefficients vanish. The bound using the actual spectral support is attained with equality.

These are finite obstructions to inferring a large low-order coefficient from cap-freeness alone. The examples impose no near-extremal density requirement, and the signed test yields no unconditional density increment for \(A\).

**COMPUTED.** The checker computes both transforms from their defining sums in exact Eisenstein arithmetic, checks the paired-digit majorant, and reconstructs the two response tables from actual integer caps. [Exact checker](../work/phase37_upper_ternary_fourier.py) · [Transcript](../work/phase37_upper_ternary_fourier.log)
