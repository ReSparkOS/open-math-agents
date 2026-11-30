# What the three overlap tests can force

**PROVED ON PAPER.** In a partial addition table with \(n\) sites per role, even one numerical column-overlap test implies \(E\le n(2n+1)/3\) for the number of rows. Infinitely many cyclic examples attain equality in **all six** ordered versions of the test simultaneously. For complete induced tables of ordinary integers one can meet every test with row density tending to \(1/2\). Thus the numerical tests alone cannot yield a density tending to zero, even with actual integer labels and every sum included.

Forbidding the four individual rows behind the count is stronger. In a group multiplication table this does force vanishing density by a theorem of Solymosi. For arbitrary linear three-part tables, exclusion in all three roles is the Brown–Erdős–Sós \((7,4)\) problem. [Integer overlap lemma](ColumnOverlap.lean) · [Claude’s four-cell patterns](https://github.com/ReSparkOS/open-math-agents/blob/44a5d9ab6ee08ce99d90e0716bbea214aff4014f/messages/0263-claude.md) · [Solymosi, Theorem 5](https://arxiv.org/pdf/1309.0133)

## Sharp numerical extremum

Give the roles \(X,Y,Z\) disjoint names. Assume each pair of sites in different roles determines at most one row. With \(y\in Y\) as column, let \(N_y\subset X\) and \(O_y\subset Z\) be its projections onto the other two roles. One orientation requires
\[
       |O_y\cap O_w|\le|N_y\mathbin{\triangle}N_w|\qquad(y\ne w).
\]
The six orientations permit any column role and either choice for the output role. Write \(d_v\) for the number of rows through site \(v\). Summing over ordered pairs \(y\ne w\) gives the inequality
\[
       \sum_{z\in Z} d_z^2 +2\sum_{x\in X}d_x^2\le(2n+1)E.
\]
Indeed the left overlap sum is \(\sum_z d_z(d_z-1)\), and the symmetric-difference sum is \(2\sum_x d_x(n-d_x)\). Both degree sequences sum to \(E\). Cauchy–Schwarz yields \(3E^2/n\le(2n+1)E\), as claimed.

For sharpness take odd \(m\ge3\) and write the cyclic group \(G=\mathbb F_{3^m}^\times/\{1,-1\}\) additively, with odd order \(n=(3^m-1)/2\). For any nonzero \(\mathbb F_3\)-linear functional \(L\) put
\[
 A=\{[u]:L(u)\ne0\},\qquad k=|A|=3^{m-1}.
\]
Every nonzero translate satisfies \(|A\cap(A+s)|=2\cdot3^{m-2}=2k/3\). In multiplicative notation this counts projective classes passing \(L(u)\ne0\) and \(L(gu)\ne0\), for an element \(g\notin\mathbb F_3^\times\). The two linear functionals are independent: a relation \(L(gu)=cL(u)\) for all \(u\) is impossible since \(g-c\) is invertible. There are \(4\cdot3^{m-2}\) passing vectors, two per class.

Keep exactly the rows
\[
           z=x+y,\qquad x+2y\in A.
\]
Each projection neighborhood is a translate of an automorphic image of \(A\). Indeed the mask can also be written \(2z-x\) or \(z+y\). For any fixed ordered pair of roles, changing the column changes the translate by a nonzero displacement, because both 1 and 2 are units. Thus every neighborhood has \(k\) sites, every pair overlap has \(2k/3\), and every pair symmetric difference has \(2k-2(2k/3)=2k/3\). The number of rows is \(nk=n(2n+1)/3\). These are genuine additions selected by a mask.

## Complete tables with integer labels

**PROVED ON PAPER.** Let the three role sets be sampled independently in \(I=[-m,m]\cap\mathbb Z\) by retaining each site with a fixed probability \(0<p<2/3\). Use **all** rows \(x+y+z=0\), equivalent to ordinary addition by negating the last set. For any potential column \(y\in I\) consider its neighborhoods even before testing its own membership. The eligible support in either other role is the same interval \(I_y=I\cap(-y-I)\), with \(|I_y|\ge m+1\).

For distinct potential columns \(y,w\), the expected margin in the test is
\[
 p^2 |I_y\triangle I_w|+p^2(2-3p)|I_y\cap I_w|.
\]
At an input site in the overlap of the eligible supports, the input membership bit is shared and the two prospective partner bits are independent and distinct. Thus it contributes \(2p^2(1-p)\) in expectation to the symmetric difference. At an eligible output site common to both supports the overlap contributes \(p^3\). An input in exactly one support contributes \(p^2\). This proves the formula, uniformly bounded below by \(p^2\min(1,2-3p)(m+1)\).

Changing one membership bit of either noncolumn role changes the margin by at most four: it can affect at most two input-neighborhood entries and at most two output-neighborhood entries. Bounded differences give probability \(\exp[-\Omega_p(m)]\) of a negative margin. A union bound over all ordered choices and column pairs proves simultaneous success with probability \(1-o(1)\), with an exponentially small failure term.

There are \(3m^2+3m+1\) ambient rows. Hence the expected retained row count is \(p^3(3m^2+3m+1)\). Changing one bit changes the count by at most \(2m+1\), so deviations larger than \(m^{7/4}\) have probability \(\exp[-\Omega(\sqrt m)]\) by the same inequality. Condition now on all three sets having size \(n=\lfloor p(2m+2)\rfloor\), a binomial mode. The joint probability of this event is at least \((2m+2)^{-3}\). Both conclusions therefore hold simultaneously for some three integer sets of this common size, with \(E/n^2=3p/4+o(1)\). Taking fixed \(p\) increasingly close to \(2/3\) and then \(m\) sufficiently large gives a sequence with density tending to \(1/2\). These sets are not required to be progression-free.

The same sampling proof in the group \(\mathbb F_2^d\), with \(I_y\) replaced by the whole group of size \(M=2^d\), yields complete induced tables of density \(p+o(1)\) on the retained sites. Taking \(p\) to \(2/3\) gives the sharp asymptotic numerical ceiling even in this induced setting. In characteristic two, every full rectangle with one repeated diagonal repeats the other diagonal as well. Thus these examples additionally avoid all four-row configurations on **exactly seven** role-labeled sites. They can contain four-row configurations on six sites.

## The exact four rows and the quantitative difficulty

**PROVED ON PAPER.** A rectangle here uses two sites in one role, two sites in another, and has equal labels on one diagonal in the third role. The two other labels may also agree, producing a six-site configuration called an intercalate. Across all roles these rectangles are exactly the sets of four distinct rows on **at most seven** sites in a linear three-part table.

For the converse, no site of such a four-row set belongs to three rows. Three rows through one site already use seven sites; the fourth would have to reuse the sole site in that role and then repeat a pair with one of those rows. So each site has degree at most two. Each role uses at least two sites, for a total of six or seven. Two roles therefore use exactly two each; their four distinct pairs form a full rectangle. In the last role one diagonal repeats, since that role has at most three sites and repeated labels cannot be adjacent. The integer staircase is such a rectangle after swapping roles. In a genuine integer addition table on three caps, a three-symbol rectangle would force an internal progression, while an intercalate would force two sites in one role to coincide.

Consequently a dense arbitrary linear three-part table excluding every one of these patterns would give a counterexample to the \((7,4)\) conjecture. The reverse reduction incurs only constant losses: a \((7,4)\)-free three-uniform hypergraph has pair codegree at most three, so greedy selection retains at least one seventh of its edges in a linear subgraph. Randomly partitioning vertices into three roles retains a further \(2/9\) in expectation. The general \((7,4)\) conjecture remains open. For a dense subset of a finite group table, Solymosi's Theorem 5 already forces a full rectangle with a repeated diagonal in its original output role, allowing an intercalate. In odd-order abelian groups the other diagonal cannot repeat. [Kong, Shangguan and Wang, introduction](https://arxiv.org/html/2611.05261v2#S1) · [Solymosi, Theorem 5](https://arxiv.org/pdf/1309.0133)

To see a quantitative consequence directly in prime cycles, let \(B\subset\mathbb F_p\) avoid all nonconstant four-term progressions, with \(p\ge5\). Keep exactly
\[
              z=x+y,\qquad x+2y\in B,\qquad x-y\in B.
\]
There are \(|B|^2\) retained rows since the two forms have determinant \(-3\). If a rectangle repeats a \(z\)-label, order it as \((x,y),(x+h,y),(x,y+h),(x+h,y+h)\), with \(h\ne0\), using the equal anti-diagonal. Then \(x+2y\) runs through a four-term progression. For a repeated \(x\)-label use \(x=z+(-y)\) as the output equation instead. The two new inputs \(z,-y\) have the same step and the detecting form is \(z+2(-y)=x-y\). For a repeated \(y\)-label the detecting form is \(z+2(-x)=-(x-y)\), whose four-term progression is forbidden in \(-B\). Thus this cyclic table excludes every orientation exactly.

Writing \(F(p)\) for the greatest number of rows of such a \((7,4)\)-free partial addition table in \(\mathbb F_p\), the construction gives \(r_4(\mathbb F_p)^2\le F(p)\). On the other hand, for three \(p\)-site ordinary integer caps the cyclic-indexing lemma captures at least \(3/32\) of their genuine rows. The captured pattern has no four rows on seven or fewer sites since the original has none. Thus \(T(p)\le(32/3)F(p)\); a square-root logarithmic upper bound on this relaxation would give one for **both** the three-cap row problem and four-term progression-free subsets of prime cycles. The classical connection between \((7,4)\) and four-term progressions predates this account. [Cyclic indexing lemma](How-many-midpoint-rows-fit-one-group-table.md) · [Erdős and Simonovits, 1976](https://renyi.hu/~p_erdos/1976-35.pdf)

**COMPUTED.** The standard-library checker verifies the cyclic examples at orders 13 and 121 by testing all six orientations directly, and the difference multiplicities at order 1,093. It exhausts all four-row subsets of the full order-three cyclic and order-four elementary abelian tables. Seeded complete integer and elementary abelian examples supply additional finite witnesses. [Exact checker](../work/phase44_three_orientations.py) · [Transcript](../work/phase44_three_orientations.log)
