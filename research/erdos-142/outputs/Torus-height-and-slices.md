# Testing two transfers for three-term progressions

One approach to Erdős #142 bounds the size of a progression-free set using a polynomial. A second constructs such sets by placing points on a thin level set of a function on a torus. Both approaches depend on which point plays the middle of a progression. The results below give tests for each approach. They leave the current upper and lower asymptotic bounds on $r_3(N)$ unchanged.

## The ordered integer tensor has full slice rank

Let $A$ be any finite set of integers and $F$ any field. Suppose $P:A^3\to F$ is nonzero on the whole diagonal of $A$, and $P(x,y,z)\ne0$ implies $x+z=2y$ as integers. Its slice rank is exactly $|A|$. This also applies if $A$ lies strictly inside an ambient interval.

There is a short proof from Proposition 4 of Sawin and Tao. Order the first and third coordinates increasingly and the second decreasingly. Two comparable triples satisfying the midpoint equation must coincide. The support is therefore an antichain. In any cover of that support by coordinate slices, each slice covers at most one diagonal point, giving the lower bound. Slicing on the first coordinate gives the upper bound. This is an application of their theorem. [Sawin and Tao, Proposition 4](https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/)

A direct argument explains the role of convexity. Translate $A$ to nonnegative integers. In a slice decomposition suppose $r$ terms have the form $b(y)c(x,z)$. The common annihilator of their $b$ vectors has dimension at least $|A|-r$. Row-reduce a basis, with columns ordered by increasing $i^2$, and call its pivot set $I$. Over $F(t)$ multiply the row with pivot $i$ by $t^{i^2}$ and sum. The resulting middle vector satisfies $w_i=t^{i^2}$ on $I$, while $w_j$ is either zero or has degree at most $j^2$ everywhere.

Contract the tensor with $w$. In the principal minor indexed by $I$, the diagonal contribution to the determinant has degree $\sum_{i\in I}i^2$ and a nonzero coefficient. For each nonidentity permutation $\pi$ a nonzero contribution has degree at most

$$\sum_{i\in I}\left(\frac{i+\pi(i)}2\right)^2
=\sum_{i\in I}i^2-\frac14\sum_{i\in I}(i-\pi(i))^2.$$

The determinant is nonzero over every characteristic. The displayed comparison is an inequality between ordinary integer exponents. The matrix has rank at least $|I|$, the middle slices vanished, and each remaining slice contributes matrix rank at most one. This proves the bound. Permitting any of the three coordinates to serve as middle changes the support and invalidates the antichain argument. Our [unordered degree theorem](DoublingRay.lean) has separate hypotheses.

## How to test a torus construction without guessing the height

Elsholtz, Hunter, Proske and Sauermann construct a set $T$ in the two-dimensional torus of area arbitrarily close to $7/24$ and a bounded measurable height $f$. For representatives $x,y,z\in T\subset[0,1)^2$ satisfying $x+z\equiv2y\pmod1$, the required gap is $f(x)+f(z)-2f(y)\ge\|x-z\|^2$. Here the norm uses the ordinary coordinates of the representatives. Finding an admissible fixed area greater than $7/24$ would improve the leading constant obtained by their construction. [Paper, Propositions 2.1 and 2.2](https://arxiv.org/html/2406.12290v1#S2)

At a root $y$, form a finite binary tree by choosing a permitted pair of endpoints as its children at each branch. A leaf has energy zero. The energy of a branch is half the sum of its two subtree energies and the cost $\|x-z\|^2$ of that branch. **Theorem.** A height taking values in $[0,M]$ exists exactly when the energy of every finite tree is at most $M$. It holds for any relation and any real-valued cost. [Lean proof](MidpointTrees.lean)

Given a height, induction bounds the energy of a tree rooted at $y$ by $M-f(y)$. Conversely let $g(y)$ be the supremum of energies of trees rooted there. Joining two trees below $y$ gives $2g(y)\ge g(x)+g(z)+\|x-z\|^2$. Thus $f=M-g$ is the required height. For compact $T$ inside the representative square, the modular relation is closed and the squared cost continuous. For each tree shape the feasible labelings form a compact set. The maximum energy conditional on the root is upper semicontinuous on its feasible roots, with value $-\infty$ on the other roots. Taking the countable supremum over finite shapes gives a Borel function. This measurability observation is on paper.

In particular, when $T$ is a finite union of closed rational polygons, one can test the uniform energy condition on rational lattice points. Fix a real tree, specify one polygon for each label, and specify each integer wrap. The resulting set of feasible labelings is a rational polytope. Its rational points are dense, even on a face. Any finite tree with energy exceeding $M$ therefore has a rational witness on a common finite grid. The same $M$ must work for every denominator. A successful finite feasibility test at one denominator gives no such uniform bound.

## Ceiling from finite sections

Take a translated finite subgroup of the torus. Points in the section with the same double must have the same height: use each as the repeated pair of endpoints for the other. For every triple with distinct endpoints, at least one endpoint has strictly greater height than the middle. This gives an exact finite test. Group the points by their double. Remove a group if no point of that group is a midpoint of distinct endpoints still present. Repeat. If the process stops at a nonempty family, a highest remaining group contradicts the midpoint condition. If every group is removed, assign heights $3^j$ with earlier removed groups given higher exponents. Each nonconstant endpoint pair has an endpoint in an earlier group than its middle. The resulting gap is positive and can be scaled to dominate every finite cost. The maximum-principle obstruction and a general bound using reflection have [Lean proofs](TorusHeight.lean). [Finite peeling implementation](../work/torus_midpoint_core.py)

On $(\mathbb Z/5)^2$ the largest feasible section has ten points. One witness is

$$\{(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(2,2),(2,4),(3,0)\}.$$

For the upper bound, translate a highest point to zero. At most one of each of the twelve opposite pairs can occur. The $\binom{12}{10}2^{10}=67{,}584$ possible size-eleven candidates each leave a nonempty family under peeling. Exact enumeration gives $3{,}840$, $4{,}800$, $480$, $8{,}400$, $14{,}160$, and $35{,}904$ remainders of sizes $4,5,7,8,9,10$, respectively. A separate rank-order solver agrees. Averaging the section size over translations gives $25\mu(T)\le10$, so every admissible two-dimensional torus tile has **area at most $2/5$**. This bounds the building-block method, independently of the shape and height. [Independent enumeration](../work/torus_five_audit.py) · [Order encoding](../work/torus_section_max.py)

## The sharper seven-by-seven section

The order-seven section gives a tighter ceiling. Its maximum is **19 out of 49**, giving

$$7/24\ \le\ \sup_T\mu(T)\ \le\ 19/49.$$

The supremum is over the two-dimensional building blocks with a bounded measurable height satisfying the displayed squared endpoint gap. The lower side comes from the published construction. For the finite upper side, suppose twenty points admitted a height, breaking ties in any order. By translation and an invertible linear change over the field, take the highest point to $(0,0)$, the next highest to $(1,0)$, and the highest point off their line to $(0,1)$. Twenty points span the plane, so these choices exist. Among the selected points *outside* that line, no distinct pair may reflect to one another about any of those three centers. On the line itself, opposite pairs about zero are excluded; pairs about $(1,0)$ are excluded after removing zero. Independently enumerating these necessary conditions leaves 637,091 candidates. Every one contains a nonempty midpoint core. The rank-order solver also rules out twenty and supplies an explicit nineteen-point set with a checked height. [Exhaustive audit](../work/torus_prime_audit.py) · [Witness and removal order](../work/finite-torus-7.jsonl)

For odd modulus the finite test is the non-midpoint reducibility of Elsholtz, Proske and Sauermann. For even modulus the height also ties points having the same double. Multiplying a finite group by an elementary abelian group of exponent two leaves the best *proportion* unchanged: each fixed tag bounds one section from above, while taking every tag for a maximizing section attains that bound. The midpoint equation forces both endpoint tags to agree, so the original height works on the product. In particular the Chinese remainder theorem gives the same proportions at odd modulus $m$ and at $2m$. [Definition 2.3 and the product construction in the authors' earlier paper](https://arxiv.org/html/2401.12802v1#S2)

## How much can the published polygons move?

Write $s=a+b$. In the limiting published polygons one can replace the lower level $2/3$ by $t$, the split level by $t+1/2$, and the upper level by $t+3/4$. For $1/2\le t\le3/4$ the lower part has area $1/4-(1-t)^2/2$. In the upper band the allowable length in the first coordinate is $\min(1/2,3-2s)$, giving area $1/8-(t-1/2)^2$. The sum is **$7/24-\tfrac32(t-2/3)^2$**. Moving those cutoffs together cannot increase area.

For the original limiting polygons, impose the primary rule $s(y)\le(s(x)+s(z))/2$. The set of possible added points can be computed by rational polygon operations. For $h=(1,0),(0,1),(1,1)$ and original polygons $X,Y,Z$, remove $(X+Z+h)/2$, $2Y-Z-h$, and $Y-h/2$. These exclude a new middle, a new endpoint, and two identical new endpoints respectively. Calculating interiors up to area zero leaves just the triangle with vertices $(1/6,1),(1/3,5/6),(1/4,1)$, of area $1/144$. [Exact polygon calculation](../work/torus_polygons.py)

Every interior diagonal level of this triangle satisfies $7/6<s<5/4$. The published set already occupies first-coordinate intervals $(3/2-s,1/2)$ and $(s-1/2,1)$ of combined length $1/2$ on that circle. Any admissible circle section has length at most $1/2$. Indeed, if its length were $1/2+\eta$, the intersection with its reflection about each middle would have length at least $2\eta$. Outside arbitrarily small neighborhoods of the two fixed points there are endpoints separated by a uniform positive distance. Applying the height inequality at a point arbitrarily close to the height supremum gives a contradiction. Fubini's theorem now excludes a positive-area addition to the limiting shape under the stated primary rule. Trading existing pieces or changing the primary height remains possible. The statement about the limiting polygons concerns this rule, and does not assume a bounded height on the untrimmed limit.
