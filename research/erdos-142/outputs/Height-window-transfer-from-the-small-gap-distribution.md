# A lower-bound test using the distribution of midpoint gaps

**PROVED ON PAPER.** Let \(T\subset\mathbb T^d\) have Haar measure \(\theta\in(0,1)\), and let \(h:T\to[0,B]\) be bounded and measurable. Sample an independent uniform middle \(Y\) and step \(Z\) on the torus. On triples in \(T\), put
\[
 g=h(Y-Z)+h(Y+Z)-2h(Y).
\]
Write \(\nu\) for the restriction of the probability law to triples whose three points belong to \(T\); its masses below are *unconditional*. Suppose \(g\ge0\) almost everywhere for this law and for some \(\beta>0\), \(C<\infty\),
\[
 \nu\{g\le u\}\le C u^\beta\qquad(0<u\le1). \tag{1}
\]
Then for all sufficiently large integer \(N\),
\[
 r_3(N)\ \ge\ c\, N(\log_2 N)^{1/4}
  2^{-2\sqrt{\log_2(1/\theta)\log_2 N\,/\,\beta}},
 \tag{2}
\]
where \(c>0\) depends only on the fixed data. In dimension two, \(\beta=1\) gives the usual coefficient using a larger class of certificates. The size of the small-gap set can take account of long zero-gap rows, null exceptions, and dependence on the middle. A squared endpoint-distance inequality is a sufficient special case. The integer deletion step is the random affine construction used for progression mass. [Earlier deletion comparison](Progression-mass-and-random-deletion.md) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## Proof with the polynomial prefactor

Increase \(C\) to at least 1, so (1) also holds at \(u>1\). With \(\lambda>0\), integrating the sublevel bound gives
\[
 \int e^{-\lambda g}\,d\nu
 =\int_0^\infty \lambda e^{-\lambda u}\nu\{g\le u\}\,du
 \le D\lambda^{-\beta},\qquad D=C\Gamma(\beta+1).
\]
Use \(k\) independent copies of the coordinates. Write \(H\) for the sum of the \(k\) site heights. Partition an interval about its site mean into half-open bins of width \(w\). With \(B\ge1\) increased if necessary, Chebyshev puts at least \(3/4\) of the product tile's mass into at most \(2+2B\sqrt{k}/w\) bins. Landing in the same bin at all three times forces \(\sum_i g_i\le2w\). The union of all the three-visit events over those bins therefore has probability at most
\[
 e^{2\lambda w}(D\lambda^{-\beta})^k
   = \left[D(2 e w/(\beta k))^\beta\right]^k
       \quad\text{at }\lambda=\beta k/(2w). \tag{3}
\]
Choose \(w=(\beta k/(2e))(\theta/D)^{1/\beta}N^{-1/(\beta k)}\). The bracket to the \(k\)-th power equals \(\theta^k/N\). Use a random slope and independent offset in the product torus. Each of the at most \(N^2/4\) increasing index rows has the row law used above. The expected initial number of visits summed across all bins is at least \(3N\theta^k/4\). Delete one point per surviving progression within each bin. Across all the bins the expected total number of deletions is at most \(N\theta^k/4\). Thus one choice of parameters and one bin gives an integer cap of size at least \(N\theta^k/[2(2+2B\sqrt{k}/w)]\). Taking \(k=\lceil\sqrt{\log_2N/(\beta\log_2(1/\theta))}\rceil\) yields (2); the loss from rounding the optimizing \(k\) is bounded. If (1) holds with every exponent smaller than \(\beta\), letting those fixed exponents approach \(\beta\) gives (2) at the leading-coefficient level.

**PROVED ON PAPER.** There is a finite-parameter version that permits genuine negative gaps. For a candidate tile, directly evaluate
\[
 M_h(\lambda)=\int_{\{Y-Z,Y,Y+Z\in T\}} e^{-\lambda g}\,dY\,dZ .
\]
Whenever \(e^{2\lambda w}M_h(\lambda)^k\le\theta^k/N\), the same bin count and cardinality bound follow. This inequality can test tiles and heights that change with \(N\); the costs of \(B\), \(w\), and the constants must then be kept explicitly. At a fixed regular scalar height, genuine gaps of both signs lead to a separate obstruction to the average row count. [Opposite-signed row test](When-signed-height-gaps-force-many-progressions.md)

## Local strong convexity and weak modular Jensen are sufficient

**PROVED ON PAPER.** Suppose a fixed finite family of convex physical charts covers the tile up to a null set. In the interior of each chart assume a uniform ordinary strong midpoint inequality
[
 (h(p)+h(q))/2-h((p+q)/2)ge kappa|p-q|^2/8,qquad kappa>0.
]
On modular rows require only the weak inequality (gge0) almost everywhere. These two conditions imply (1) with (eta=d/2). Long rows may have exactly zero gain, including physical progressions of odd torsion order. There need not exist any alternative height with strict gain on every long row of this support.

Indeed, discard physical chart boundaries. Fix an interior middle (y) and partition steps in a fundamental cube by the two endpoint charts and two wrap vectors, allowing overlaps and counting them in an upper bound. Each resulting open step domain is convex. On it (G_y(z)=h(y-z)+h(y+z)-2h(y)), with wraps fixed, is continuous and strongly convex as a function of (z). Continuity inside charts follows from local bounded midpoint convexity. By Fubini and continuity in the step, (G_yge0) throughout each such full-dimensional branch for almost every (yin T). If (z,z') both have gap at most (u), apply both endpoint strong midpoint inequalities to get
[
 0le G_y((z+z')/2)le u-(kappa/4)|z-z'|^2.
]
Thus the low-gap steps on a branch have diameter at most (2sqrt{u/kappa}). There is a fixed finite bound on the number of branches, so their conditional Haar measure is (O(u^{d/2})), uniformly for almost every eligible middle. Integration proves the claim.

**COMPUTED.** For rational open rectangles and heights of the form (|p-a_j|^2+c_j), the companion verifier minimizes the weak gap exactly over every nonempty chart and carry combination. Long zero-gap rows are allowed in this test. [Exact checker](../work/phase34_weak_box_referee.py) · [Transcript](../work/phase34_weak_box_referee.log)

**PROVED ON PAPER.** The threefold torus pullback of a nonempty open certified tile includes a complete three-point torsion orbit above each of its points. Every member of that orbit is a midpoint of the other two. Summing the three proposed strict inequalities gives a contradiction, so the pullback admits no strict modular height at all. Its pulled-back height is nevertheless locally strongly convex on each lifted strongly convex chart, and its small-gap law is unchanged. In particular, finite cyclic orbits that invalidate strict admissibility cannot by themselves eliminate candidates for this weaker transfer.

### Which strict obstructions still apply?

**PROVED ON PAPER.** Remove chart boundaries, and, if charts overlap, use their interiors with their original heights. Continuity on the open row domains upgrades the almost-everywhere weak inequality to every remaining modular row. For a fixed middle, there is at most one zero-gap step in each step branch: the diameter estimate above with (u=0) proves this. Let (J_0) bound the number of branches. For an odd prime (p), let (E_p) be the sum, over nonzero (p)-torsion steps (z), of the Haar measures of middles supporting a zero-gap row at that step. The nonzero (p)-torsion step sets for distinct primes are disjoint. Integrating the bound per middle gives (sum_p E_ple J_0	heta), hence (E_p	o0).

Take a uniformly translated full (p)-torsion grid. It has (	heta p^d) expected occupied sites and (p^dE_p) expected oriented zero-gap rows of nonzero step. Delete their middles. A remaining finite grid subset inherits strict Jensen on all nonconstant rows; on that finite sample the strict gaps can be rescaled to unit size. Consequently the maximum strict occupied fraction on ((mathbb Z/p)^d) is at least (	heta-E_p). Thus a uniform strict upper bound along any unbounded sequence of primes also bounds the area of these weak tiles. A single-prime obstruction can instead sit in an exact zero-gap orbit of the tile. This observation concerns density; it does not give a uniform height cap on the finite samples. [Finite height criterion with explicit caps](Coprime-height-blocks-with-sparse-equality-rows.md)

**PROVED ON PAPER.** There is also a continuous necessary condition. For any positive-measure measurable subset (Asubseteq T), choose middles (y_j) in (A) with height tending to its essential supremum, discarding all exceptional parameters in the small-gap and Fubini statements. Both endpoints of a reflected pair in (A) have height at most that supremum for almost every step. The low-gap estimate therefore makes (|Acap(2y_j-A)|	o0). Compactness of the torus and continuity of the convolution (1_A*1_A) give a translate with zero intersection measure. In particular for every measurable footprint (F),
[
 |Tcap F|le |F|-	frac12min_v|Fcap(v-F)|.
]
Indeed deleting (Fsetminus T) can destroy at most twice its measure in the intersection of a set and its reflection. This transfers a strict-height reflection obstruction to weak charts. [Reflection and slice obstructions](Slice-density-relaxation.md)

## An elementary ceiling for the exponent inside an open tile

**PROVED ON PAPER.** If \(T\) contains a nonempty open ball, no bounded measurable \(h\) with \(g\ge0\) almost everywhere on modular rows can satisfy (1) with \(\beta>d/2\). Choose a smooth nonnegative test function \(\phi\le1\) of positive integral compactly supported inside that ball. For every sufficiently small \(z\), its support and both translates stay inside \(T\). For almost every such \(z\),
\[
 0\le\int \phi(y)g(y,z)\,dy
 =\int h(y)\,[\phi(y+z)+\phi(y-z)-2\phi(y)]\,dy
 \le C_\phi\|z\|^2 .
\]
Extend \(h\) by zero off \(T\) to make the change of variables global. For a suitable fixed \(K>0\), Markov's inequality gives \(\phi(y)\,dy\)-mass at least \(\tfrac12\int\phi\) to sites with \(g(y,z)\le K\|z\|^2\). Integrate over the ball \(\|z\|\le\sqrt{u/K}\). This gives \(\nu\{g\le u\}\ge c_\phi u^{d/2}\) for small \(u>0\). No differentiability of the height is used.

**Example.** Take a tile with a squared physical chord certificate and pull it back under multiplication by an integer \(m>1\) on the torus, pulling the height back as well. The row law and its small-gap distribution are exactly preserved by the Haar-preserving map on \((Y,Z)\). Yet distinct points of one algebraic fibre can occur as endpoints with zero gap, for instance using a torsion step in the kernel when \(m\ge3\). A uniform positive squared physical endpoint-chord bound for this pulled-back height fails. This example describes the broader scope of (1) and gives the same coefficient as the original tile.

**IDEA.** To improve the present planar lower bound with a fixed tile having interior, search for larger area at the optimal small-gap exponent 1. A candidate with an exactly weak midpoint inequality can be tested by bounding the volume of its near-equality configurations, including every new modular wrap. This route has not supplied a larger tile here.

