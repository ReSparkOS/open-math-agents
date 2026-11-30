# The cost of carries on a mixed-radix ellipsoid

**PROVED ON PAPER.** In the classical digit construction, varying every radix and tilting, translating or rescaling the ellipsoid cannot improve Behrend's leading coefficient \(2\sqrt2\) if each digit alphabet occupies at most half its radix, rounded up. The same coefficient holds for much larger digit alphabets whenever the number of collisions between distinct digit sums is subexponential in \(\sqrt{\log N}\). The bound applies to the **actual largest level**, however the quadratic and the level depend on \(N\).

## Statement

Use radices \(B_i\ge2\) with \(N=\prod_i B_i\), alphabets \(D_i\subseteq\{0,\ldots,B_i-1\}\) of sizes \(a_i\ge1\), and ordinary positional encoding \(\pi\). Let \(P=\prod_i a_i\) and \(L=\log_2N\). Take any nonempty subset \(S\) of the digit product lying on a single level of a real positive-definite quadratic polynomial, including arbitrary linear and cross terms. Write \(D=\log_2(N/|S|)\). Define
\[
 K=\max\left(1,\frac{\prod_i(2a_i-1)}{N}\right),\qquad
 \kappa=\frac{\prod_i |D_i+D_i|}{|\pi(\prod_iD_i)+\pi(\prod_iD_i)|}.
\]
Here \(\pi\) extends linearly to sums before the carries are performed. Thus \(\kappa\) is the average number of **distinct vectors of digit sums** producing a single integer sum. All quantities below use base-two logarithms.

Uniformly over all these choices as \(N\to\infty\),
\[
  D+\log_2 K\ \ge\ (2\sqrt2-o(1))\sqrt L .
\]
In particular:

* If \(a_i\le\lceil B_i/2\rceil\) for all \(i\), then \(K=1\). This includes irregular choices of digit positions inside each radix.
* Always \(K\le2\kappa\). Indeed \(|D_i+D_i|\ge2a_i-1\) on the line, and the integer sumset has at most \(2N-1\) elements. Consequently \(D+\log_2\kappa\) satisfies the same asymptotic bound. For digits with unique decoding of distinct coordinatewise sums, \(\kappa=1\).
* For a union of \(J\) levels, even with different quadratics, use the largest component and add \(\log_2 J\) to the loss. For different digit alphabets use the largest \(K\) among the components. The leading bound persists for \(J=2^{o(\sqrt L)}\) when every \(K=2^{o(\sqrt L)}\).

The coefficient is sharp in the class. Take \(d\) evenly sized alphabets \(\{0,\ldots,m-1\}\) in radix \(2m\), and one level of the sum of coordinate squares. There are at most \(dm^2+1\) levels. Along \(d\to\infty\), choose \(\log_2(2m)=d/2+O(1)\). Then \(L=d^2/2+O(d)\), and one level has loss at most \(d+2\log_2m+O(\log d)=(2\sqrt2+o(1))\sqrt L\). These levels are progression-free because the digit addition has no carries and the squared norm is strictly convex. [Behrend's original construction](https://doi.org/10.1073/pnas.32.12.331)

## Lattice points on an arbitrary ellipse

**PROVED ON PAPER.** Uniformly over all real positive-definite quadratic polynomials in two variables, a level has \(M^{o(1)}\) integer points in \(\{0,\ldots,M-1\}^2\) as \(M\to\infty\).

With at most four points the assertion holds immediately. Otherwise choose five. No three are collinear, since the restriction to any line has positive quadratic coefficient. The five evaluation rows on the six monomials \(x^2,xy,y^2,x,y,1\) are independent. For each point the product of two lines through the other two pairs vanishes on those four and is nonzero at the selected point. The signed minors of the evaluation matrix therefore give a nonzero integer equation
\[
 ax^2+bxy+cy^2+dx+ey+f=0
\]
proportional to the original equation. All coefficients have size at most \(H=120M^8\), by the determinant expansion and the degrees of the five largest-degree columns. Choose the sign with \(a>0\), so \(\Delta=4ac-b^2>0\).

For \(U=\Delta y+2ae-bd\), \(V=2ax+by+d\), and \(n=(2ae-bd)^2+\Delta(d^2-4af)\), the map \((x,y)\mapsto(U,V)\) is injective, and on the conic
\[
 U^2+\Delta V^2=n,\qquad 0<n\le34H^4.
\]
A zero value would give at most one point. Extract the square part of \(\Delta\) and absorb it into \(V\). It suffices to show that \(X^2+qY^2=n\) has at most \(4\tau(n)\) integer solutions for any squarefree \(q\ge1\).

First count primitive solutions for a positive right-hand side \(s>1\). Then \(Y\) is invertible modulo \(s\), since a prime divisor of both would also divide \(X\). The residue \(r=X/Y\bmod s\) satisfies \(r^2\equiv-q\bmod s\). There are at most \(2\cdot2^{\omega(s)}\) choices: for an odd prime power coprime to \(q\) there are at most two roots; for a power of two coprime to \(q\) there are at most four. At a prime dividing \(q\), its first power has one root and higher powers have none by squarefreeness. Combine by the Chinese remainder theorem.

For two solutions in one residue class, their determinant \(XY'-X'Y\) is divisible by \(s\). Also
\[
 (XX'+qYY')^2+q(XY'-X'Y)^2=s^2 .
\]
For \(q>1\) the determinant vanishes, leaving at most a point and its antipode. For \(q=1\) a nonzero determinant forces orthogonality, leaving at most four points including the antipodes. When \(q=1\) the congruence has no roots modulo four, so in that case there are at most \(2^{\omega(s)}\) residue classes. Thus both cases give at most \(4\cdot2^{\omega(s)}\) primitive solutions. For \(s=1\) the same bound of four points follows directly. Grouping all solutions by their coordinate gcd \(g\), we obtain the stated bound from
\[
 \sum_{g^2\mid n}2^{\omega(n/g^2)}=\tau(n).
\]
Both sides multiply over distinct primes, and the sum for a prime power \(p^j\) equals \(j+1\). Finally, \(\tau(n)\le C_\varepsilon n^\varepsilon\) for every \(\varepsilon>0\): large primes satisfy \(j+1\le2^j\le p^{\varepsilon j}\), and finitely many small primes contribute a fixed factor. The polynomial height bound for \(n\) gives the asserted uniform \(M^{o(1)}\).

## Entropy of the digit product

**PROVED ON PAPER.** Write \(u=\log_2(N/P)\) and \(v=\log_2(P/|S|)\), so \(D=u+v\). By the definition of \(K\),
\[
 u+\log_2 K\ \ge\ \sum_i\log_2(2-1/a_i).
\]
It suffices to consider sequences with \(D+\log_2 K=O(\sqrt L)\); any sequence violating the claimed asymptotic has this property. Every non-singleton alphabet contributes at least \(\log_2(3/2)\) to the sum, so there are \(O(\sqrt L)\) of them. On a line parallel to any one coordinate, the ellipsoid has at most two points. Consequently \(v\ge\log_2 a_i-1\), hence \(\log_2 a_i=O(\sqrt L)\). Since \(\log_2(B_i/a_i)\le u\), also \(\log_2 B_i=O(\sqrt L)\) uniformly in \(i\).

Call an alphabet large when \(\log_2 a_i>L^{1/4}\), and let \(k\) be their number. Small alphabets together contribute \(O(L^{3/4})\) to \(\log_2 P\), so the large ones carry at least \(L-O(L^{3/4})\) bits. Hence \(k\) tends to infinity. The sum on the right above is at least \(k-o(\sqrt L)\). Choose the two largest alphabets, with sizes \(a_i,a_j\); their logarithms sum to at least \(2(L-O(L^{3/4}))/k\).

Now fix all other coordinates. The remaining two-dimensional level is empty, a point or an ellipse. In a box of side \(M=\max(B_i,B_j)\) it has at most \(M^{o(1)}=2^{o(\sqrt L)}\) points by the uniform lemma. Summing over the other coordinates gives
\[
 v\ \ge\ \log_2(a_i a_j)-o(\sqrt L).
\]
Putting the losses together and applying arithmetic-geometric mean yields
\[
 D+\log_2K\ \ge\ k+\frac{2(L-O(L^{3/4}))}{k}-o(\sqrt L)
 \ \ge\ 2\sqrt{2(L-O(L^{3/4}))}-o(\sqrt L).
\]
This proves the assertion.

**Consequence for the current construction.** An exact ellipsoid reaching the [shifted coefficient](ShiftedCutHeadline.lean) in a full digit box must have \(\log_2\kappa\ge(2\sqrt2-2.656742-o(1))\sqrt L\), or distribute its mass across a corresponding number of levels. The [modular tile argument](ShiftedCutTile.lean) permits carries and uses a piecewise height. The penalty for collisions is necessary even for the size of a level: every vertex of a binary digit cube lies on the sphere centered at its all-halves vector, and its positional image fills the entire interval. The theorem above leaves such heights, thick shells cut by additional constraints, and the unrestricted integer extremal problem open.

## Verification

**LEAN-CHECKED.** The square-completion identity, coordinate injection, determinant obstruction and final optimization are formalized in [MixedRadixConic.lean](MixedRadixConic.lean). The uniform lattice count, digit-product estimate and asymptotic theorem above are paper proofs.

**COMPUTED.** An exact [referee](../work/phase20_conic_referee.py) recovers every ellipse containing five or more points on the squares of sides 4, 5 and 6. On each square the largest intersection has eight points. An [independent enumeration](../work/phase20_conic_pencil_referee.py) through four-point conic pencils recovered every entry of the histogram. [Independent transcript](../work/phase20_conic_pencil_referee.log) The script also checks the norm bound at 42,000 pairs of positive parameters. Run it with the three arguments `4 5 6`. [Transcript](../work/phase20_conic_referee.log)

