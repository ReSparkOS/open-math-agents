# When can a single binary choice decrease progression mass?

**PROVED ON PAPER.** For a measurable base set \(A\subseteq[0,1)\) of positive measure, let \(B\) choose one of the two preimages of each point of \(A\) under circle doubling. Write \(\Lambda\) for Haar progression mass and \(R(A)=\Lambda(A)/|A|^3\). The following test decides whether some measurable choice gives \(R(B)<R(A)\), including arbitrarily fine subdivisions of the base.

On \(L^2(A)\), with ordinary Lebesgue measure, form the symmetric integral operator with kernel
\[
 K(x,z)=1_A((x+z)/2)-1_A\big(((x+z)/2+1/2)\bmod1\big).
\]
A strict decrease is possible exactly when this operator is not positive semidefinite. When \(A\) is any antipodally disjoint union of cells of an even grid, a finite combinatorial test decides the answer for **all measurable lifts**.

## From midpoints to a quadratic form

Let the sign \(\sigma(x)\in\{-1,+1\}\) specify the selected inverse branch. Conditional on two independent uniform endpoints in \(B\), their images \(x,z\) are independent uniform points of \(A\). If the endpoint branches agree then the possible midpoint projected to the base is the ordinary midpoint \((x+z)/2\); opposite branches select its antipode instead. If that projected point belongs to \(A\), exactly one of its two lifts belongs to \(B\). Since the two modular midpoints of the endpoints are equiprobable,
\[
 \Lambda(B)=\frac{\Lambda(A)}8+\frac1{16}
   \int_{A^2}\sigma(x)K(x,z)\sigma(z)\,dx\,dz .
\]
The choice of signs on null sets has no effect on this calculation. Since \(|B|=|A|/2\), a strictly negative quadratic form is exactly a strict improvement in normalized mass.

The infimum of this form over signs equals its infimum over measurable profiles \(|f|\le1\). To see this, partition \([0,1)\) into successively finer dyadic intervals. On each cell of \(A\), choose a sign with the same integral as \(f\) on that cell; Lebesgue measure is nonatomic. These signs converge weakly to \(f\) in \(L^2(A)\), by testing first against dyadic step functions. The bounded kernel is Hilbert–Schmidt, hence compact, so the quadratic forms converge. If the operator has any negative quadratic direction, truncation and rescaling give a bounded negative direction. In the positive-semidefinite case the zero profile shows the infimum is zero. Quantitatively, a negative eigenvalue \(-\lambda\) gives a normalized eigenfunction \(v\) with \(\|v\|_\infty\le\sqrt{|A|}/\lambda\), by Cauchy–Schwarz in the eigenvalue equation. Testing \(f=\lambda v/\sqrt{|A|}\) gives \(\inf_B\Lambda(B)\le\Lambda(A)/8-\lambda^3/(16|A|)\).

## A complete finite test

Let \(A\) be a union of cells \(I_i=[i/m,(i+1)/m)\) with even \(m\), and suppose no two occupied cells differ by \(m/2\). Then \(K=1\) almost everywhere on \(I_i\times I_i\) for every occupied \(i\). On a cross rectangle \(I_i\times I_j\), the two possible values of \(K\) are given by the endpoint cell formula, for \(d=0,1\):
\[
 k_d(i,j)=1_A^{\rm cells}(\lfloor(i+j+d)/2\rfloor)
 -1_A^{\rm cells}\big(\lfloor(i+j+m+d)/2\rfloor\bmod m\big).
\]
They occur on the two half-square triangles where the fractional cell coordinates sum below and above one.

If any such rectangle has two different values, the operator is indefinite. For a positive-semidefinite operator, every zero-mean function supported in \(I_i\) has zero quadratic energy and so must be annihilated by the operator (apply Cauchy–Schwarz for its semidefinite form). This forces \(K\) to be constant in its \(I_i\) coordinate on each cross rectangle; applying the same argument with \(j\) forces constancy there too. One proof is to test against arbitrary zero-mean step functions on the two cells, which are dense in the two mean-zero spaces.

Otherwise the kernel is a finite matrix of constants \(k(i,j)\in\{-1,0,1\}\) with diagonal \(+1\). It is positive semidefinite exactly when every two consecutive nonzero entries \(k(i,j),k(j,l)\) satisfy
\[
 k(i,l)=k(i,j)k(j,l).
\]
Indeed the Gram vectors of such a matrix are unit vectors; an entry \(\pm1\) identifies two of them up to sign, while a zero entry makes them orthogonal. Conversely, the displayed consistency condition partitions the indices into disjoint cliques with consistent signs. Give each clique a different orthonormal vector and apply those signs. In this case a branch pattern balanced on each occupied pixel attains equality in the normalized mass. These arguments decide the sign-lift problem even when the allowed choices vary inside the original pixels.

**COMPUTED.** On the 24-cell base with occupied mask \(\mathtt{406201}\) in hexadecimal, the cross rectangle with indices 9 and 14 takes both values, so another decrease is possible. A search confined to one branch per original cell gives a larger ratio on the subsequent lift. Splitting each cell in two first and then optimizing the ten branch signs reduces the actual normalized mass from \(96/125\) to \(18/25\). This is an instance where the finite test identifies a real decrease missed by the coarse alphabet. [Complete test](../work/phase20_complete_selectors.py) · [Refinement certificates](../work/phase20_refined_lifts.log) · [Infinite example and its positive limit](Iterated-binary-lifts-on-the-circle.md)

**PROVED ON PAPER.** For a union of separated cells thickening an ordinary cap as in the [circle variational theorem](Progression-mass-and-random-deletion.md), all distinct-component entries vanish: neither possible modular midpoint belongs to the cap window for any two distinct endpoint components. Each component's diagonal rectangle has value \(1\). Thus one binary lift cannot strictly lower its normalized mass, even using arbitrary measurable branch choices. Two binary lifts can do so at a uniform multiplicative rate by the [four-selector construction](Complete-dyadic-selectors-and-progression-mass.md).

