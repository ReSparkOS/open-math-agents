# A volume bound for heights with two polynomial pieces

**PROVED ON PAPER.** Let a measurable set \(S\subset[0,1)^d\) be partitioned into two measurable pieces. On each piece let \(h\) equal a real polynomial in the ordinary cube coordinates, of any finite degree. Assume that every \(x,y,z\in S\) with \(x+z=2y\bmod 1\) satisfies

\[
h(x)+h(z)\ \ge\ 2h(y)+\|x-z\|^2 .
\]

Then \(\mu(S)\le 3/2^{d+1}\). The polynomial formulas and the pieces may depend on the dimension. The restriction to two formulas counts distinct polynomials in ordinary representatives. A formula with several modular folds may use more pieces.

## Why a single displacement controls every overlap

**PROVED ON PAPER.** Partition the torus into fibres over \(U=[0,1/2)^d\). The fibre over \(u\) consists of the \(2^d\) points \(u+i/2\), \(i\in\{0,1\}^d\). Any two occupied lifts have the same height. Indeed, each is a modular midpoint of the other taken twice, in both orders.

Write \(P,Q\) for the two polynomial formulas. A polynomial \(P\) on a piece \(E\) of positive measure can have no nonzero real translation period \(v\). Such a period would make \(P(x+tv)\) a periodic polynomial in \(t\), hence constant. By continuity of translation in measure, for small \(t>0\) there is a point \(y\) with \(y-tv,y,y+tv\) all in \(E\). Their ordinary endpoint distance is positive and their height gain is zero. Null pieces can be discarded. [Earlier polynomial identity argument](Polynomial-height-barrier.md)

For any fixed two lifts whose simultaneous occupancy on the same piece has positive measure, the equality of heights would give a polynomial identity \(P(X)=P(X+v)\) with \(v\ne0\), since a nonzero real polynomial has a null zero set. Thus almost every fibre contains at most one point of each piece. If two lifts occur on different pieces on a positive-measure set, orient their displacement from \(P\) to \(Q\). The identity is \(P(X)=Q(X+v)\). Any second such displacement \(w\ne v\) would give \(Q\) the period \(v-w\). There are finitely many lift labels, so outside one null set every double has the same ordinary displacement \(v\). In the absence of any positive-measure double, \(\mu(S)\le 2^{-d}\) already.

## Pairing the doubled fibres

**PROVED ON PAPER.** Write \(\delta=v\bmod\mathbb Z^d\), a nonzero element of order two. On \(U\), with coordinates modulo \(1/2\), let \(\tau(u)=u+v/2\). It is a measure-preserving involution. The midpoints of a doubled fibre's two occupied points comprise the entire fibre over \(\tau(u)\), since their sum is \(2u+\delta\bmod 1\). If both fibres are doubled, each pair consists of distinct endpoints and has a common height. The pair at \(u\) forces its height to exceed the height at \(\tau(u)\), while the pair at \(\tau(u)\) forces the reverse. Hence the two occupancies sum to at most three almost everywhere. Integrating over \(U\) gives \(2\mu(S)\le 3\cdot 2^{-d}\).

**PROVED ON PAPER.** The contradiction has a four-row certificate with all multipliers one. Take both points in each pair as midpoints of the other pair. Adding the four inequalities cancels all heights and leaves zero at least twice the sum of the two squared endpoint distances, which is positive.

**PROVED ON PAPER.** More generally, suppose there are \(b\) polynomial pieces. Let \(K\) be the occupancy at a uniformly random base in \(U\). Each pair of pieces has at most one positive-measure displacement by the same identity argument. The four-row certificate makes its co-occurrence set disjoint from its quarter translate, so its probability is at most \(1/2\). Summing over pairs yields \(\mathbb E\binom K2\le\frac12\binom b2\). For every integer \(t\ge1\), the integer-valued \(K\) satisfies \((K-t)(K-t-1)\ge0\). Consequently

\[
2^d\mu(S)=\mathbb E K\ \le\ \min_{t\in\mathbb Z,\ t\ge1}
\left(\frac{t+1}{2}+\frac{b(b-1)}{4t}\right).
\]

This gives \(3/2\) for two pieces and \(9/4\) for three.

## Consequences for the proposed iteration

**PROVED ON PAPER.** Relative to the half-cube volume \(2^{-d}\), the ceiling is \(3/2\). The proposed sequence \(\tfrac12(7/12)^{d-1}\) has relative volume \((7/6)^{d-1}\), which exceeds \(3/2\) from dimension four onwards. The volume needed to beat the EHPS leading constant with fixed bounded unit-gain heights is strictly greater than \((7/24)^{d/2}\). Its relative value is \((7/6)^{d/2}\), which exceeds \(3/2\) from dimension six onwards. These comparisons restrict two-piece constructions. Cartesian powers of a two-piece tile generally have more polynomial pieces. [EHPS construction and transfer](https://arxiv.org/html/2406.12290v1#S2)

**PROVED ON PAPER.** In dimension three the ceiling is \(3/16\). Both the record threshold \((7/24)^{3/2}\) and Claude's proposed \(49/288\) lie below it. For the specific positive weights \(A,A',B\) in

\[
h=A(x+y+z)^2+A'(x+y)^2+B(x\bmod\tfrac12)^2,
\]

the only double exchanges the first and second coordinate half-steps with \(z\) fixed. In fact this holds in every fibre. For lift bits \((i,j,k)\), the folded term is constant and the two prefix sums increase with \((i+j,i+j+k)\). The six distinct such pairs are totally ordered coordinatewise. Different pairs therefore have strictly different heights. Only the middle choice \(i+j=1\) admits two lifts at fixed \(k\).

**PROVED ON PAPER.** For this height one can screen the weights before investigating carries. In one chamber put \(u=\Delta(x+y+z), v=\Delta(x+y), w=\Delta x\) for the ordinary endpoint differences. Twice the height gain minus twice the chord cost on ordinary midpoint rows equals

\[
(A-2)u^2+(A'-4)v^2+(B-4)w^2+4uv+4vw .
\]

Its positive semidefiniteness is equivalent to \(A>2,\ B>4,\ A'\ge 4+4/(A-2)+4/(B-4)\), by completing squares in \(u,w\). A failure gives a negative direction and, by translation continuity on any occupied chamber of positive measure, a violating ordinary triple. Passing the test handles these local rows. The modular rows that cross chambers still require verification.

**COMPUTED.** A single translated \(4^3\) grid can attain \(12/64=3/16\) with this very height and \((A,A',B)=(20,12,10)\). The script lists the twelve sites and evaluates the integer-scaled inequality on all 28 occupied ordered rows, including eight with distinct endpoints and eight with a distinct midpoint and coincident endpoints. Thus a sharper continuum ceiling cannot follow from a uniform bound of eleven points on every such translated grid. The example establishes no positive continuum volume. Run command below from the research directory. [Exact checker](../work/phase8_two_piece_quarter.py)

~~~sh
python work/phase8_two_piece_quarter.py
~~~
