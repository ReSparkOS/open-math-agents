# How much degree does one check coordinate need?

**PROVED ON PAPER.** Let \(f:\mathbb F_p^n\to\mathbb F_p\) be represented by a polynomial of total degree at most \(m\ge2\), with \(n\ge3\). Write \(M=2\lfloor m/2\rfloor\). If \(p>M^4\), its full graph contains a nonconstant three-term arithmetic progression. Consequently a scalar map with progression-free graph on three or more input coordinates must have representing degree at least \(p^{1/4}\). A companion construction shows that such full graphs exist for every sufficiently large prime. [Constructive escape](Compressed-finite-field-graphs.md)

**PROVED ON PAPER.** The obstruction survives some deletion. For each fixed \(m\), at least \((1/(6m)-o_m(1))p^n\) graph points must be deleted to leave a progression-free subset, uniformly in the coefficients as \(p\to\infty\). When the ternary Hessian determinant vanishes identically, the fraction that can survive on that ternary graph tends to zero. These are statements about a full finite-field graph. An integer digit encoding can have different progression relations.

## Invertible Hessian at the center

Three inputs suffice, by restricting to a slice with all other coordinates fixed. A proper graph row through a center \(x\) is equivalent to a nonzero step \(v\) with
\[
 G_x(v)=f(x+v)+f(x-v)-2f(x)=0.
\]
The step polynomial is even, has degree at most \(M\), and starts in degree two with the Hessian form \(v^t H(x)v\).

Suppose \(H(x)\) is invertible. The projective null directions of its ternary quadratic form constitute a nonsingular conic over \(\mathbb F_p\) with \(p+1\) points. Indeed, diagonalize the form and equate the sum of the first two scaled squares to the negative third coefficient: two subsets of size \((p+1)/2\) must intersect. This gives a rational point; lines through it parametrize the conic, with the tangent accounting for the original point. Each pair of distinct null directions spans a plane, and no three are in one plane. On that plane the quadratic term has two distinct rational linear factors.

In such a plane the restriction of \(G_x\) has an ordinary split double point at the origin. At least one absolutely irreducible component through the origin is defined over \(\mathbb F_p\). To see this explicitly, choose a null vector \(u\) and another direction \(w\) in the plane with \(u^tH(x)w\ne0\). The polynomial \(G_x(t(u+s w))/t^2\) vanishes at \((s,t)=(0,0)\) with nonzero \(s\)-derivative. The unique geometric component at this smooth point is fixed by Frobenius. It is not contained in \(t=0\), since the restriction to that line is the nonzero quadratic \((u+s w)^tH(x)(u+s w)\). Off \(t=0\) the substitution is invertible in its image chart. Its component therefore maps onto a dense subset of an absolutely irreducible plane component of the **original** polynomial. The degree of that component is at most \(M\).

The projective plane curve bound of Aubry and Perret gives at least \(p+1-(M-1)(M-2)\sqrt p\) rational points on the component. Remove the origin and at most \(M\) points at infinity. There remain at least
\[
 B=p-M-(M-1)(M-2)\sqrt p
\]
distinct nonzero steps in the plane, with \(B>0\) when \(p>M^4\). There are \(p(p+1)/2\) planes from pairs of rational null directions, and each nonzero vector belongs to at most \(p+1\) planes. Thus **every such center has at least \(pB/2\) nonzero steps**. [Aubry–Perret, Corollary 2.5](https://www.math.univ-toulouse.fr/~perret/Fichiers/Scan-Weil.Singulier.pdf)

If \(\det H\) is a nonzero polynomial, its degree is at most \(3(m-2)\). The elementary polynomial zero bound gives at least \(p^3-3(m-2)p^2\) invertible centers. To recall this bound, a nonzero polynomial of total degree \(h\) in \(n\) variables has at most \(h p^{n-1}\) zeros, by induction on \(n\) and the univariate root count. In particular the set of invertible centers is nonempty in the stated range.

## Identically singular Hessian

**PROVED ON PAPER.** Work over the rational function field of the three input variables. Let \(r<3\) be the generic rank of \(H\). Fix a nonzero \(r\)-row, \(r\)-column minor \(P\) (for rank zero take \(P=1\)). Solve \(HV=0\) for a vector of rational functions \(V\), prescribing its nonpivot coordinates to a fixed nonzero vector. The pivot rows span the full row space, and the only possible poles lie on \(P=0\). Set \(\partial_V=\sum_i V_i\partial_i\).

Differentiating \(V^t H V=0\) with respect to each input, the terms differentiating \(V\) vanish. Symmetry of third derivatives then gives \((\partial_V H)V=0\). Differentiating \(HV=0\) now gives \(H(\partial_V V)=0\). Every free coordinate of \(\partial_V V\) is zero, so the invertible pivot minor forces \(\partial_V V=0\).

In particular \(\partial_V\nabla f=HV=0\). All positive-order straight directional derivatives of \(\nabla f\) in direction \(V\) vanish as rational identities: repeated application of \(\partial_V\) differentiates only the polynomial factors since \(\partial_V V=0\). At every rational \(x\) with \(P(x)\ne0\), ordinary Taylor expansion along the straight line with direction \(v=V(x)\) is valid since \(m<p\). It yields
\[
 \nabla f(x+tv)=\nabla f(x),\qquad
 f(x+tv)=f(x)+t\,\nabla f(x)\cdot v .
\]
The direction is nonzero by construction. The graph contains the entire affine line above it. There are at least \(p^3-s p^2\) such centers, with \(s=r(m-2)\).

The same lines bound arbitrary pruning of this case. Along a line just obtained, differentiating the gradient identity gives \(H(x+tv)v=0\). At every other point of that line where \(P\ne0\), the pivot system has the same unique solution \(v\), since its free coordinates are the same. The good points therefore partition into lines with at most \(s\) omitted points on each, using the degree of \(P\) and \(P(x)\ne0\). The number of distinct lines is at most \(p^3/(p-s)\). A progression-free subset of the graph occupies at most \(r_3(p)\) points on each line, by using ordinary representatives for its line parameter. Including all bad points gives the bound \(s p^2+p^3 r_3(p)/(p-s)\), which is \(o_m(p^3)\) by Roth's theorem.

## Deletions in the invertible case

**PROVED ON PAPER.** Count ordered rows whose centers have invertible Hessian. There are at least \(T=(p^3-3(m-2)p^2)\,pB/2\). A specified good center occurs in at most \(m p^2\) rows, since \(G_x\) is a nonzero polynomial. A specified endpoint \(y\) in either role also occurs in at most \(m p^2\) rows unless \(f(y+2v)-2f(y+v)+f(y)\) is identically zero in \(v\).

There is at most one exceptional endpoint. Two distinct ones would give two affine dilations \(z\mapsto 2z-y\) under which \(f\) transforms by the same slope 2. Composing one with the inverse of the other gives a nonzero translation \(a\) with \(f(z+a)=f(z)+c\). Iteration over the prime field gives \(f(z+ta)=f(z)+tc\) for every \(t\). Since \(m<p\), comparison of coefficients yields \(\nabla f(z)\cdot a=c\) as a polynomial identity; hence \(H(z)a=0\), contradicting a nonzero Hessian determinant. The exceptional endpoint contributes at most \(2p^3\) rows in its two roles. Any deletion set hitting all rows therefore has size at least \((T-2p^3)/(3m p^2)\). This proves the claimed positive proportion. For \(n>3\), partition into parallel three-dimensional slices and apply the alternatives separately.

The argument for the Hessian uses only differentiation in characteristic larger than the degree. Related characteristic-zero results about polynomials with vanishing Hessian are classical. [Garbagnati and Repetto on the Hessian problem](https://arxiv.org/abs/0802.0959)

**COMPUTED.** A separate implementation takes a polynomial and a center, finds a null direction and a polar partner, searches for the row and substitutes all three points back into the original graph. It also checks the entire line restriction and constant gradient coefficientwise in singular examples. The examples cover degrees 2, 5 and 8 and generic ranks 0 through 3. [Script](../work/phase31_degree_referee.py) · [Transcript](../work/phase31_degree_referee.log)

**LEAN-CHECKED.** The exact quartic two-input obstruction has a direct elementary proof over every prime \(p\ge5\). The all-degree genus estimate and the singular-Hessian argument above are paper proofs. [Checked binary quartic theorem](QuarticGraphNormalForm.lean) · [Low-degree classification](Quartic-graphs-over-prime-fields.md)

