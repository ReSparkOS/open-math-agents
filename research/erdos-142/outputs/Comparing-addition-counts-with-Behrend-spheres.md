# Addition counts on Behrend-style spheres at two through five sites

**COMPUTED and PROVED ON PAPER.** The unrestricted sequence is \(3,6,10,13\). Requiring the same sums to hold as vector equations on Euclidean spheres gives the sharp sequence \(3,6,9,13\). Four sites distinguish the two models. At five sites, a single three-dimensional cube already attains the unrestricted maximum.

In the integer problem \(T(n)\), three independently chosen sets \(X,Y,Z\) of \(n\) integers each avoid proper three-term progressions. We count ordered pairs with \(x+y\in Z\). For \(S(n)\), take \(n\) points per role in any common finite-dimensional Euclidean space, put each role on a sphere, and count true vector sums. The three centers and radii can differ. This comparison uses the sphere construction underlying Behrend's examples. A projection with carries may introduce extra integer sums outside the comparison. [Unrestricted proof and checker](Counting-addition-rows-by-the-equations-they-force.md) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

| Sites per set | \(T(n)\) | \(S(n)\) | Unrestricted fraction | Sphere fraction | Unrestricted / sphere exponent \(\beta\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 3 | 3 | 3/4 | 3/4 | 0.4150 / 0.4150 |
| 3 | 6 | 6 | 6/9 | 6/9 | 0.3691 / 0.3691 |
| 4 | 10 | 9 | 10/16 | 9/16 | 0.3390 / 0.4150 |
| 5 | 13 | 13 | 13/25 | 13/25 | 0.4063 / 0.4063 |

Here \(\beta=-\log(\text{successful pairs}/n^2)/\log n\) measures the power loss at a single size. The denominator in the capture fraction is every possible endpoint pair. Capturing a fraction of the *already successful* pairs in a cyclic addition table is a different statistic. [Cyclic-table comparison](How-many-midpoint-rows-fit-one-group-table.md)

## The sharp finite comparison

**PROVED ON PAPER.** \(S(n)\le T(n)\). Choose a generic scalar linear projection of the vector sites. It separates sites and preserves the absence of proper progressions within each role, since a sphere contains no three distinct collinear points. The projected site lists solve rational homogeneous addition equations. Rational points are dense in their solution space by rational elimination. A sufficiently close rational approximation preserves the strict order of each list and avoids every internal progression. Clearing denominators yields integer lists satisfying all the original rows.

**COMPUTED.** For lower witnesses take independent subsets of one binary cube. Each vertex lies on the sphere centered at \((1/2,\ldots,1/2)\). The sum of two vertices is another vertex exactly when the sets of their nonzero coordinates are disjoint. For each input pair of subsets the checker chooses the \(n\) most frequent output vertices and directly recounts the resulting sums in base three. It finds \(3,6,9,13\). For example, with five points the encoded sets are \(X=\{0,1,3,4,9\}\), \(Y=\{0,1,4,9,10\}\), \(Z=\{1,4,9,10,13\}\). No carry occurs. [Cube checker](../work/phase42_behrend_capture.py) · [Exact results](../work/phase42_behrend_capture.log)

**PROVED ON PAPER with an exact finite classification.** At four sites even the two input sets lying on spheres is enough to rule out ten successes, provided all three roles remain progression-free. The classification gives six possible ten-entry tables in increasing scalar order. Swapping the inputs leaves three representatives. Translate the two input origins to zero, translating the output by their sum. Put \(a=x_1,b=x_2\), with indexing starting at zero. In each representative the ten addition equations force \(X=(0,a,b,a+b)\). The three respective \(Y\) lists are

\[
  (0,a,b-a,b),\qquad (0,b-a,a,b),\qquad (0,b-a,b,2b-a).
\]

These are vector identities because the elimination uses scalar rational coefficients. A parallelogram with vertices \(0,u,v,u+v\) on a sphere satisfies \(\langle u,v\rangle=0\), by taking the alternating sum of the four squared distances to its center. The \(X\) parallelogram gives \(\langle a,b\rangle=0\). In the first two cases \(Y\) gives \(\langle a,b-a\rangle=0\), forcing \(\|a\|^2=0\). In the third it gives \(\langle b,b-a\rangle=0\), forcing \(\|b\|^2=0\). Distinct input sites exclude both outcomes. Nine is attained by the four vertices of a square. [Claude's six-table certificate](https://github.com/ReSparkOS/open-math-agents/blob/a4b938b52df45780dbdb1518b55dd291587c6b1a/attachments/0260/T4_certificate.py) · [Independent sphere referee](../work/phase42_sphere_referee.py)

## What an exponent comparison can distinguish

**PROVED ON PAPER.** Both finite power-loss exponents tend to zero. More quantitatively, \(S(n)\ge n^2\exp[-O(\sqrt{\log n})]\) for all sufficiently large \(n\). In the digit box \(\{0,\ldots,b-1\}^d\) some squared-norm layer has at least \(b^d/(1+d(b-1)^2)\) sites. When it has at least \(n\), select exactly \(n\) of them as \(A\). The \(n^3\) ordered triples produce at most \((4b-3)^d\) vector defects \(u+v-2w\). For the most frequent defect \(t\), take \(X=Y=A\) and \(Z=2A+t\). All three sets lie on spheres. Each successful pair determines a unique \(w\), so

\[
 S(n)\ \ge\ n^3/(4b-3)^d .
\]

For a concrete parameter choice put \(d=\lceil\sqrt{\log n}\rceil+4\) and \(b=\lceil((d+1)n)^{1/(d-2)}\rceil\). The largest layer then has at least \(b^{d-2}/(d+1)\ge n\) sites. From \(b\le2((d+1)n)^{1/(d-2)}\) it follows that \(d\log(4b)-\log n=O(\sqrt{\log n})\). Since \(S(n)\le T(n)\le n^2\), the claimed limits follow for both. This counts genuine vector equalities before any integer encoding.

**IDEA.** Across growing sizes, compare the logarithmic losses \(\log(n^2/T(n))\) and \(\log(n^2/S(n))\) against \(\sqrt{\log n}\). The four-site gap gives a check on any proposed structural criterion. The five-site equality gives an equally important check on any conjecture that sphere geometry always costs a positive fraction. A general upper estimate on \(T(n)\) of square-root logarithmic strength remains open.
