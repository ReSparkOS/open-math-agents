# An exact search over unit midpoint equations

**COMPUTED.** Among all \(m\)-element ordinary progression-free sets of integers, with arbitrary diameter, the verified maximum numbers of unordered endpoint pairs of opposite parity with lower rounded midpoint in the set are

| \(m\) | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 12 |

For \(m=8\), the maximizing example \(\{0,4,6,7,9,13,15,27\}\) has ten pairs. Excluding eleven required 4,353,681 nodes in the C++ search. Its inputs are the size and a directly checked lower witness. It uses integer arithmetic and no optimization or satisfiability solver.

For \(m=9\), adding 16 to that example gives twelve pairs. The search excluded thirteen in 321,837,487 nodes.

## Why the search covers unbounded integer sets

**PROVED ON PAPER.** Translate and order the sites as \(0=a_0<a_1<\cdots<a_{m-1}\). A pair \(i<k\) is counted exactly when \(a_i+a_k-2a_j=1\) for one \(i\le j<k\). If \(i=j\), then \(k=i+1\), since the two sites differ by one. For \(i<j<k\) the cap condition prohibits the same form from being zero.

At every node, each \(a_i\) is represented by an integer affine numerator divided by a common positive denominator. Initially the \(m-1\) parameters are the unconstrained sites \(a_1,\ldots,a_{m-1}\). A branch fixes one more unit equation. If its numerator after moving the right-hand side is \(c_0+\sum c_jt_j=0\), eliminate a parameter with \(c_j\ne0\) by substitution. Divide all numerators and the denominator by their common gcd. The remaining free parameters are original site variables and therefore integers in every genuine model. The search may retain additional fractional assignments for eliminated parameters. All of its pruning tests are necessary for a genuine integer model.

* An affine numerator must allow an integral site value. This requires the gcd of its variable coefficients and the denominator to divide its constant. A fixed site difference must be an integer and at least the difference of its indices.
* An identically zero midpoint residual at three distinct positions, or a previously rejected unit equation that has become an identity, makes the node impossible. A variable equation whose coefficient gcd does not divide its constant cannot give another unit row.
* Count distinct possible endpoint pairs, including those already forced. For every possible site-parity assignment, discard same-parity pairs. If none of the parity assignments contains every forced pair and at least the target number of possible pairs, no integer solution remains.
* Order the surviving equations. Branch on the first equation that additionally holds, marking all earlier ones as rejected. Within one ordered set a pair has at most one occupied rounded midpoint. If no additional equation holds, its count is already known. A node reaching the target on forced pairs raises an unresolved-pattern error and cannot produce an upper-bound certificate.

These branches cover every ordered integer model. Each inclusion reduces the free dimension by one. The parity tests allow every pattern with the first site even because it has been translated to zero. The checker aborts on an arithmetic range violation. Every lower witness is tested for ordinary progressions and rounded pairs before searching. The mathematical statement is a finite exact computation with unbounded variable domains.

**COMPUTED.** Build the linked C++20 source with a compiler supporting 128-bit integer intermediates. Pass 9 as the program argument to check every listed size. A shorter Python checker uses arbitrary-precision integer arithmetic and omits parity-cut pruning. It verifies sizes 2 through 7 by default. [C++ source](../work/phase40_dual_incidence_fast.cpp) · [Transcript](../work/phase40_dual_incidence_fast.log) · [Python checker](../work/phase40_dual_incidence_search.py) · [Python transcript](../work/phase40_dual_incidence_search.log)
