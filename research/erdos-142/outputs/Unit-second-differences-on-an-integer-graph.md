# An equivalent upper-bound problem on one integer sequence

Let \(K(m)\) be the largest number of pairs \((j,d)\), \(d\ge1\) and \(0\le j-d<j+d<m\), for which an integer sequence \(f(0),\ldots,f(m-1)\) satisfies

\[
 D_df(j):=f(j-d)+f(j+d)-2f(j)=1,
\]

subject to \(D_df(j)\ne0\) for **every** admissible \(j,d\). Values have no size restriction. Write \(T(n)\) for the maximum number of ordered successes \(x+y=z\) on three independent, progression-free, \(n\)-site integer sets.

**PROVED ON PAPER.** For every positive \(m,n\),

\[
 2K(m)\le T(m),\qquad K(12n)\ge \tfrac{3}{64}T(n).
\]

Thus a square-root logarithmic upper bound on the proportion of unit second differences, for these arbitrary integer sequences, would give the same logarithmic exponent for the unrestricted integer problem. The losses are absolute in both the number of sites and the number of successes. [Reduction between the unrestricted count and the Roth bound](Counting-addition-rows-by-the-equations-they-force.md)

For the first inequality choose an integer \(C>4\max_i |f(i)|+1\). The values \(a_i=f(i)+Ci\) are distinct and form a cap. An ordinary midpoint equality first forces equally spaced indices by the size of \(C\), then would give a zero second difference unless the three indices coincide. Each unit difference gives two ordered endpoint pairs in \(A\times A\) whose sum belongs to \(2\cdot A+1=\{2a+1:a\in A\}\). Both \(A\) and the latter set are caps.

For the other direction, use the [cyclic indexing lemma](How-many-midpoint-rows-fit-one-group-table.md) to index the three optimal lists bijectively modulo \(n\). At least \(3T(n)/32\) genuine rows satisfy \(i+j=k\bmod n\). Using representatives from \(0\) to \(n-1\), at least half of these have the same integer value \(r=i+j-k\), either \(0\) or \(n\). In a sequence of length \(12n\) enter the following sites:

| Role | Index | Value |
|---|---:|---:|
| Left endpoint \(x_i\) | \(2i\) | \(16x_i\) |
| Middle \(z_k\) | \(5n+k\) | \(8z_k+1\) |
| Right endpoint \(y_j\) | \(10n+2j-2r\) | \(16y_j+3\) |

The three index ranges are disjoint and in the stated order. The values are a cap: modulo 8 the tags \(0,1,3\) permit only a constant-tag midpoint relation, and each individual role is progression-free. Fill empty sites one at a time with distinct integers preserving this property; only finitely many values are excluded at each step. Each retained row is now an index progression with unit second difference, and different rows give different index progressions.

## What sign changes are necessary?

**PROVED ON PAPER.** If the index interval can be partitioned into \(b\) contiguous pieces on each of which \(f\) is strictly convex or strictly concave, then \(K_f\), the unit count of this particular sequence, satisfies \(K_f\le12mb\). More generally, a partition into \(b\) arbitrary subsequences on which the graph is strictly convex or concave in the original index gives \(K_f\le6mb^2\). Pieces of one or two sites can be assigned either sign.

For a successful triple, if the two endpoints have the same curvature sign, hold the middle site fixed. As \(d\) varies, the two varying terms have positive coefficients and their sum is strictly convex or strictly concave as long as their pieces stay fixed. If the endpoints have opposite signs, hold the endpoint whose sign agrees with the middle fixed. The other endpoint has coefficient \(1\) and the middle has coefficient \(-2\); again the two functions of \(d\) have the same strict curvature after these multipliers. Composing with an increasing or decreasing nonconstant affine change of index preserves the sign. A strictly convex or strictly concave function can take the same value at most twice on an ordered domain. There are three choices of fixed role and at most \(m\) fixed sites. In the contiguous case the two moving indices travel monotonically, hence cross at most \(2(b-1)\) boundaries between them. In the subsequence case there are at most \(b^2\) ordered pairs of pieces. This proves the bounds even without the zero-difference exclusion.

**PROVED ON PAPER.** In particular, if \(f\) has \(\rho m^2\) unit differences, it needs at least \(\rho m/12\) contiguous curvature pieces. For a single strictly convex integer sequence each adjacent curvature is at least one and \(D_df(j)\ge d^2\); only \(d=1\) can work. The signed integer sequence of adjacent curvatures \(a_i=f(i+2)-2f(i+1)+f(i)\) determines all the tests by

\[
 D_df(j)=\sum_{s=-(d-1)}^{d-1}(d-|s|)a_{j-1+s}.
\]

Conversely every integer list of adjacent curvatures can be integrated twice, starting with arbitrary integer values at indices zero and one. The remaining unrestricted question is therefore about a single signed list: how often can its triangularly weighted interval sums equal one if none is zero? In particular, all scales obey \(D_{2d}f(j)=D_df(j-d)+2D_df(j)+D_df(j+d)\).

**IDEA.** A proof could charge unit sums at many spacings to cancellations of opposite curvatures that force a zero somewhere else. The example \(f(i)=i(i-1)/2\) has \(D_df(j)=d^2\), so every allowed test at spacing one succeeds although no test gives zero. Counting sign changes alone is too weak, since the number of pieces may grow linearly. The six- and eight-row examples show that following connected equations can reveal a progression invisible to the four-row tests. [Certificates beyond four rows](Propagating-equalities-in-a-cyclic-addition-table.md)

**COMPUTED.** The exact checker compares both counts in the tagged construction, the triangular formula, doubling, and the two piece bounds on small examples. [Checker](../work/phase44_unit_curvature.py) · [Transcript](../work/phase44_unit_curvature.log)
