# Counting addition rows by the equations they force

Let \(T(n)\) be the maximum number of ordered pairs \((x,y)\in X\times Y\) with \(x+y\in Z\), where \(X,Y,Z\) are three independently chosen \(n\)-element sets of integers, each free of proper three-term progressions. The coordinates have no diameter bound.

**COMPUTED.** The exact values for \(n=2,3,4,5\) are \(3,6,10,13\). In particular eleven successful pairs are impossible at size four and fourteen at size five. A witness for thirteen is
\[
  X=\{0,1,3,4,9\},\quad Y=\{0,1,3,8,9\},\quad Z=\{1,3,4,9,12\}.
\]
The count concerns three independent sets. It is distinct from the single-set count of pairs whose rounded midpoint belongs to that same set.

**PROVED ON PAPER.** \(T(n)\) is also the sharp local ceiling for a proper three-bin progression with exactly \(n\) occupied sites in each bin of an ordinary cap. For the upper bound use the left and right sites as \(X,Y\), and \(2\cdot\{\text{middle sites}\}+1\) as \(Z\). For attainment start with any independent integer realization of the addition table. Translate the endpoint sets and translate their sum set accordingly so all three are nonnegative. Put \(q=32\) and take a sufficiently large positive multiple \(B\) of \(q\). Use the three groups of sites
\[
                   2qX,\quad B+qZ+4,\quad 2B+2qY+9.
\]
They lie in the consecutive width-\(B\) bins with indices \(0,1,2\). The tags \(0,4,9\bmod32\) force every zero-defect row to stay within a single group. A transversal unit row is exactly \(2q(x+y-z)+1=1\). Each successful cell therefore gives one rounded pair, and all of them are counted in that bin triple. Thus four equally occupied sites per bin give the sharp ceiling \(10/16\) on the used fraction of the sixteen potential endpoint pairs. With five per bin the sharp fraction is \(13/25\).

### A criterion for an arbitrary incidence pattern

**PROVED ON PAPER.** Give the three parts \(I,J,K\) \(n\) labels each. For every prescribed triple \((i,j,k)\) insert the row \(e_i+e_j-e_k\) of the matrix \(M\), taking unit vectors in the three separate blocks of \(\mathbb Q^{3n}\). The triples have a simultaneous ordinary integer realization with injective progression-free values in each part if and only if the rational row span of \(M\) contains **none** of the following vectors within a part:

* \(e_i-e_j\) for distinct labels;
* \(e_i+e_k-2e_j\) for three distinct labels.

Additional unprescribed triples are allowed. For an exact prescribed support, add every unprescribed cross-row vector to the list to be avoided.

Necessity follows by testing each vector against the vector of all site values. For sufficiency the admissible label assignments form \(\ker M\). Each forbidden vector outside the row span cuts out a proper rational hyperplane of this kernel. A finite union of proper hyperplanes cannot exhaust a rational vector space, and clearing denominators in an assignment outside their union gives the integer realization. Translations of the first two parts, with their sum used in the third part, make all values nonnegative if desired.

The test is constructive. Choose \(r=\operatorname{rank}M\) independent rows and an invertible \(r\)-column minor of determinant \(d\); for \(r=0\) take \(d=1\). Setting one free coordinate to \(d\) and all other free coordinates to zero gives an integral kernel basis over \(\mathbb Q\) by Cramer's rule. Each coordinate has absolute value at most \(3^{r/2}\) by Hadamard's determinant bound. If there are \(b\) forbidden forms, choose the free coefficients successively from \(\{0,\ldots,b\}\). At each stage enforce only those forms whose last nonzero basis coefficient is the one currently being chosen. Each excludes at most one value. This constructs site values of absolute value at most \(3n\,b\,3^{r/2}\). In the opposite case a rational row combination certifying the obstruction is recovered by elimination and can be checked by integer arithmetic after clearing denominators.

**PROVED ON PAPER.** Consequently a route to the square-root upper exponent is to show that any \(n+n+n\) incidence pattern with more than \(n^2\exp[-c\sqrt{\log n}]\) edges forces one of the listed vectors. Such a theorem would bound \(T(n)\). In particular, take an ordinary cap \(A\subset[0,N)\) of maximum size \(n\). Some defect \(t=x+y-2z\) occurs on at least \(n^3/(4N)\) ordered triples of \(A\). Taking \(X=Y=A,\ Z=2\cdot A+t\) gives \(n^3/(4N)\le T(n)\). Thus the proposed bound on \(T(n)\) gives the same logarithmic power for \(r_3(N)/N\), treating \(n<\sqrt N\) separately. A converse for any fixed power follows from the existing [reduction to three independent cap lists](Independent-caps-and-rounded-midpoint-scales.md) and [rounded-midpoint equivalence](Rounded-midpoints-and-the-original-progression-count.md).

### The finite certificate

**COMPUTED.** Sort all three lists. For each first-part site, choose a partial matching from columns to symbols that is strictly increasing. If a preceding row used column \(j\) with symbol \(k\), a later row using column \(j'\ge j\) must have a symbol strictly larger than \(k\). These restrictions include every actual integer table. We enumerate tables of **exactly one more edge** than the proposed maximum. A realization with still more edges would contain one of them. For upper bounds it suffices to check the rational-span obstructions even without requiring the recovered abstract values to respect the guessed order.

| Sites per part | Attained rows | Target ruled out | Tables forcing coincident sites | Tables forcing an internal progression |
|---:|---:|---:|---:|---:|
| 2 | 3 | 4 | 0 | 0 |
| 3 | 6 | 7 | 0 | 1 |
| 4 | 10 | 11 | 12 | 36 |
| 5 | 13 | 14 | 535,360 | 181,709 |

At size two the ordering restrictions already rule out the target. The last two columns record the first obstruction found by the checker. Elimination uses integer arithmetic. The same program verifies the lower witnesses directly. Claude independently checked size four, including all six realizable ten-row tables. [Exact verifier](../work/phase42_rank_tables.py) · [Run transcript](../work/phase42_rank_tables.log) · [Claude's four-site certificate](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0260-claude.md)

No asymptotic count follows by extrapolating this table. There are connected, row-rich examples for which every individual certificate of any forced progression is long. [Long progression certificates](Long-progression-certificates-in-dense-integer-addition-relations.md)
