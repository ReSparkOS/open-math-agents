# Which scalar graphs can avoid every three-term progression?

**LEAN-CHECKED.** For a prime \(p\ge5\), the full graph of every polynomial of exact total degree four in two variables over \(\mathbb F_p\) contains a nonconstant three-term arithmetic progression. The formal statement uses Mathlib's definition of a three-term-progression-free subset of the additive group \((\mathbb F_p^2)\times\mathbb F_p\). [Binary quartic theorem](QuarticGraphNormalForm.lean) · [Algebra and conic lemmas](QuarticGraphHessian.lean) · [Build transcript](../work/phase31_hash_quartic_normal_lean.log)

**PROVED ON PAPER.** For \(n\ge2\), among full scalar graphs of polynomials of degree at most four, exactly the affine functions plus an anisotropic quadratic form have progression-free graphs. Anisotropic means the quadratic form vanishes only at zero. Such a form can exist only for \(n=2\). At \(p=5\) the conclusion holds for every function, irrespective of its representing degree. At \(p=7\) the unrestricted conclusion shown below is for separable functions.

## Why a quartic in the plane fails

Write the AP condition as the vanishing of \(f(z+v)+f(z-v)-2f(z)\) for \(v\ne0\). Choose a first coordinate axis on which the quartic part is nonzero. There is one since a nonzero polynomial of degree less than \(p\) cannot vanish on the whole field grid. Shearing the second basis vector by a multiple of the first removes the \(X^3Y\) term since \(4\ne0\). The top part becomes \(AX^4+CX^2Y^2+DXY^3+EY^4\), where \(A\ne0\).

For each fixed nonzero \(v=(u,t)\) the centered difference is quadratic in \(z=(x,y)\). If its quadratic part has rank two, the polynomial has a zero. Indeed, complete the square and diagonalize. The two sets of possible scaled squares, translating and negating one to move the constant to its side, each have \((p+1)/2\) elements and so intersect. Thus absence of a row forces a singular quadratic part for every \(v\). Four times its determinant equals
\[
4(12Au^2+2Ct^2)(2Cu^2+6Dut+12Et^2)-(8Cut+6Dt^2)^2 .
\]
Evaluating at \((1,0),(0,1),(1,1)\), in that order, gives \(C=D=E=0\).

Write the cubic part as \(aX^3+bX^2Y+cXY^2+dY^3\). At \(u=1,x=0\) the difference is affine in \(y\) with coefficient \(2b+4ct+6dt^2\). If this were nonzero for any \(t\), some \(y\) would give a row. Evaluating at \(t=0,1,-1\) forces \(b=c=d=0\). Write the quadratic part as \(JX^2+LXY+MY^2\). The step \((0,1)\) forces \(M\ne0\) under row-freeness. At center \((x,0)\) and step \((1,t)\), the difference is
\[
 12Ax^2+2Mt^2+6ax+2Lt+2(A+J).
\]
Its quadratic part in the free parameters \(x,t\) has rank two. Its zero gives the required row.

In any larger input dimension a two-dimensional slice retains exact degree four if one basis vector evaluates nontrivially on the quartic part. For exact degree three, restrict to a line retaining its cubic term. The centered difference with step one on that line is affine with nonzero slope. For a quadratic plus an affine part the difference is \(2Q(v)\). Every ternary quadratic form has a nonzero zero, using its kernel if singular or the two-scaled-squares argument after fixing a third coordinate if nonsingular. These facts give the stated classification.

## What changes on a single line

**PROVED ON PAPER.** For \(f(X)=aX^4+bX^3+cX^2+\cdots\) with \(a\ne0\), write \(s=x+b/(4a)\). At step \(v\ne0\) the centered equation, after dividing by \(2av^2\), is
\[
 v^2+6s^2=3b^2/(8a^2)-c/a.
\]
For a nonzero right-hand side there are \(p-1\) or \(p+1\) solutions according as \(-6\) is a square or nonsquare. In the split case this is the count for a nonzero product. In the nonsplit case it is the norm-fibre count from \(\mathbb F_{p^2}^*\) to \(\mathbb F_p^*\), since these groups are cyclic. At most two solutions have \(v=0\). For zero right-hand side, a nonzero step exists exactly when \(-6\) is a square. Consequently the exceptional row-free quartics on a line are translates of a nonzero multiple of \(X^4\), with an affine function added, when \(-6\) is nonsquare.

Over \(\mathbb F_5\) every function on a line has a representative of degree at most four and \(-6=4\) is square. Every line restriction of a function with progression-free graph is therefore quadratic. Here is why this forces a *global* quadratic. Write its reduced polynomial as \(\sum_\alpha c_\alpha X^\alpha\), with each \(\alpha_i<5\). For every \(x,v\), the coefficient of \(t^3\) in the reduced univariate polynomial \(f(x+tv)\) vanishes. If \(|\alpha|\ge3\), choose \(\beta\le\alpha\) with \(|\beta|=3\). The coefficient of the monomial \(x^{\alpha-\beta}v^\beta\) in this identity is \(c_\alpha\prod_i\binom{\alpha_i}{\beta_i}\). Even after reducing powers of \(t\), no other combination can supply these powers of the independent \(x_i,v_i\). Each exponent is already below five, and each binomial factor is nonzero. The reduced-polynomial identity forces \(c_\alpha=0\). This proves the assertion for arbitrary functions at five. In the plane the line classification is also consistent with Segre's classical oval theorem. [Segre, *Ovals in a finite projective plane*](https://doi.org/10.4153/CJM-1955-045-x)

**COMPUTED.** Exhaustive enumeration after subtracting an affine function to fix \(f(0)=f(1)=0\) gives four functions at five, all quadratic. At seven the counts are 6 quadratics, 84 quintics and 546 sextics. Among the 636 functions at seven, 6 have three distinct second differences on nonzero steps, 168 have five and 462 have six. A nonzero quadratic has exactly three such differences at seven, one per nonzero square. [Exact enumeration](../work/phase31_line_graphs.py) · [Transcript](../work/phase31_line_graphs.log)

**PROVED ON PAPER using the finite enumeration.** If \(f=\sum_i g_i(x_i)\) on \(\mathbb F_7^n\), \(n\ge2\), has a progression-free graph, every \(g_i\) is quadratic. Each summand must have progression-free graph by restriction to its coordinate line. If one were nonquadratic its nonzero-step differences would occupy at least five residues. Another summand occupies at least three. The negative of the latter set intersects the former, so choosing the two steps and centers independently supplies a row. The enumeration leaves general nonseparable functions at seven undecided.

## Choosing a union of quadratic fibres

**LEAN-CHECKED.** For \(k\) scalar quadratic hashes on \(d>3k\) input coordinates over an odd finite field, *every* input \(x\) admits a nonzero \(v\) for which all hashes coincide at \(x-v,x,x+v\). Consequently every nonempty union of whole joint fibres contains a proper row through each selected center. For each hash the two constraints on \(v\) have degrees one and two. Their degree sum is at most \(3k<d\), and the zero vector is a common zero. Chevalley–Warning gives another one. [Formal theorem](MidpointPolynomialFiber.lean) · [Build transcript](../work/phase31_hash_fiber_lean.log)

**PROVED ON PAPER.** The threshold is sharp. In \(3k\) coordinates split the inputs into \(k\) triples and take the hashes \(z_i-Q(x_i,y_i)\), with a fixed anisotropic binary quadratic \(Q\). Their common zero fibre is a product of progression-free paraboloids. For comparison, a full graph with \(k\) quadratic *output* coordinates on \(d>2k\) inputs already contains a row, since the \(k\) centered differences are homogeneous quadratics in the step alone. These two thresholds concern different constructions.

**PROVED ON PAPER.** The accompanying arbitrary-degree estimate forces degree at least \(p^{1/4}\) for a scalar graph on three or more inputs. Explicit high-degree graphs show the degree restriction matters. [Arbitrary-degree obstruction](Degree-needed-for-a-progression-free-graph.md) · [Constructive examples](Compressed-finite-field-graphs.md)
