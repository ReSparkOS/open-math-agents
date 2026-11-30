# A one-circle functional for the integer Roth number

**PROVED ON PAPER.** Let \(U\) be any measurable subset of the unit circle, with Haar measure \(\mu\), and let
\[
 \Lambda(U)=\int_{\mathbb T^2}1_U(y-t)1_U(y)1_U(y+t)\,dy\,dt .
\]
For \(N\ge1\) put \(P_N=\lfloor(N-1)^2/4\rfloor\), the number of increasing three-term progressions in \(\{0,\ldots,N-1\}\). The following LEAN-CHECKED two-sided comparison holds for every \(N\):
\[
 \frac{31}{128}r_3(N)\ \le\
 \sup_{U\subseteq\mathbb T}\{N\mu-P_N\Lambda(U)\}\ \le\ r_3(N).
\]
Even restricting the supremum to unions of cells of the one-dimensional grid of side \(4N\) preserves both inequalities. Thus removing the universal short-step avoidance condition changes the scope of the method: after one-point deletions, one circle can recover the unrestricted integer extremal order within an absolute factor. The maximizing windows may have extremely many disconnected pieces.

Minimum progression densities and their relationship with Roth's theorem have a substantial literature. Croot studied minima at fixed density on large prime cyclic groups, and Candela and Sisask developed convergence results for these normalized counts. We use the explicit finite comparison and its geometric restrictions as reproducible statements; no priority claim about the general variational approach is intended. [Croot, Canadian Mathematical Bulletin](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/minimal-number-of-threeterm-arithmetic-progressions-modulo-a-prime-converges-to-a-limit/5B1C14A4603DF2F9C02880A9E2B895E4)

[Candela and Sisask](https://arxiv.org/abs/1212.3681)

## Proof of the finite comparison

**PROVED ON PAPER.** Choose a uniform slope and an independent uniform offset on the circle. Select every integer whose orbit position belongs to \(U\). The expected size is \(N\mu\). For an increasing progression of step \(j>0\), its middle is Haar and independent of the slope. Its step on the circle is \(j\) times that slope and is therefore also Haar. Its survival probability is \(\Lambda(U)\). Deleting every middle of a surviving progression removes at most the number of such progressions and leaves a progression-free set. Taking expectations gives the upper inequality. The same proof works on \(\mathbb T^d\), including with independent thinning probability \(q\in[0,1]\); its certified density is
\[
 \alpha=q\mu-q^3(P_N/N)\Lambda(U).
\]

For the reverse inequality, choose a progression-free \(A\subseteq\{0,\ldots,N-1\}\) of size \(r=r_3(N)\) and put
\[
 U=\bigcup_{a\in A}[2a/(4N),(2a+1)/(4N)).
\]
Then \(\mu=r/(4N)\). Independently uniform endpoints \(X,Z\) and one of their two equiprobable modular midpoints have the same law as \((y-t,y+t,y)\) above. This follows from the surjective torus homomorphism \((y,t)\mapsto(y-t,y+t)\) with kernel of size two. Conditional on endpoints in cells \(2a,2c\), the lower midpoint cell is \(a+c\) and the upper is \(a+c+2N\). The upper cell is outside every marked cell. The lower can be marked only when \(a+c=2b\) for \(b\in A\), which forces \(a=b=c\). Thus precisely one midpoint branch succeeds per same-cell endpoint pair, and
\[
 \Lambda(U)=\frac{r}{2(4N)^2}=\frac{r}{32N^2}.
\]
Substituting \(P_N\le N^2/4\) proves the lower inequality. This representation starts from an integer cap. **LEAN-CHECKED.** The integer deletion inequality, four inverse-doubling branch count for the marked cells, and factor 31/128 for an extremal integer set have been machine checked. The independent Haar proof integrates the interval wedges and checks that the two circle conventions have equal mass. The 19-source clean build tests the literal supremum and the row count independently. [Full variational theorem](CircleMassVariational.lean) · [Haar calculation](ArcMidpointMass.lean) · [Clean transcript](../work/phase20_circle_scope_clean.log) [Deletion theorem](OrbitDeletion.lean) · [Marked-cell theorem](ProgressionMassWitness.lean)

## An equivalent square-root target

**PROVED ON PAPER.** An integer upper bound \(r_3(N)\le C_0 N\exp[-c\sqrt{\log N}]\) with positive constants is equivalent to the existence of \(C>0\) such that every measurable \(U\subseteq\mathbb T\) of positive measure satisfies
\[
 \boxed{\ \Lambda(U)\ \ge\ \mu\exp[-C\log^2(e/\mu)]\ } .
\]
Here and below the logarithms are natural. The integer implication of the box follows by substituting the witness above, for which \(\Lambda/\mu=1/(8N)\). Conversely the finite upper comparison gives \(r_3(n)/n\ge\mu-n\Lambda/4\). Take \(n=\lfloor\mu/\Lambda\rfloor\). If the ratio is at least 2, then \(n\ge\mu/(2\Lambda)\) and \(r_3(n)/n\ge3\mu/4\). The assumed integer upper bound now bounds \(\log(\mu/(2\Lambda))\) by \(c^{-2}\log^2(4C_0/(3\mu))\), after enlarging \(C_0\) to cover small \(n\). If \(\Lambda=0\), taking \(n\to\infty\) in the same comparison contradicts the assumed upper bound. Bounded ratios are absorbed by the constant. This equivalence concerns the square-root scale; a sharp leading coefficient is a further question.

## A geometric lower bound for actual progression mass

**PROVED ON PAPER.** Suppose that on almost every line parallel to coordinate \(i\) the actual set \(U\subseteq\mathbb T^d\) agrees up to null sets with a finite union of arcs. Let \(K_i\) be the average number required over the other coordinates, counting a whole circle as one arc. For \(0<\mu=|U|\) and all finite \(K_i\),
\[
 \Lambda(U)\ \ge\ \frac{\mu^{\,d+1}}{(d+1)!\,\prod_i K_i}.
\]
The constant is exact for a short single interval in one dimension. A one-sided translation by \(s\) of one interval loses at most \(|s|\) in measure. Integrate this estimate over the sections and telescope over coordinates to see that either endpoint misses \(U\), among middles in \(U\), on a set of measure at most \(2\sum_iK_i|t_i|\). Thus the overlap at step \(t\) is at least \((\mu-2\sum_iK_i|t_i|)_+\). Since \(K_i\ge\mu\), its positive cross-polytope fits in \([-1/2,1/2]^d\). Integration in each orthant gives the formula.

For example, assume \(\mu\le e^{-\lambda d}\) and \(\bar K=(\prod K_i)^{1/d}\le e^{Ad}\) for fixed \(\lambda>0,A\ge0\), allowing the shapes and the thinning probability to vary with \(N\). If the deletion certificate \(\alpha\) above is positive, then
\[
 -\log\alpha\ \ge\
 \left(\frac{\lambda}{\sqrt{\lambda+A}}-o(1)\right)\sqrt{\log N}.
\]
Indeed \(P_N\ge N^2/8\) for \(N\ge4\). Positivity and the overlap bound give
\[
 \log N\le \log8+2\log(1/q)+\log((d+1)!)+d\log(\bar K/\mu).
\]
Let \(s=\log(1/\alpha)\). Then \(s\ge\log(1/q)+\log(1/\mu)\) and \(d\le s/\lambda\). For \(d\ge2\) the right side is at most \(ds+Ad^2+O(d\log(d+1))\). For \(d=1\) it is \(O(1)+2s\). This proves the estimate. The coordinate counts concern the retained window: a complicated subset of a simple tile can evade the geometric restriction. The expected-deletions argument also leaves room for a more efficient way to remove heavily overlapping progressions.

For Cartesian products of intervals inside an admissible tile the strongest guarantee provided by this first-moment calculation is of order √N. [Product-window proof and extensions](Product-window-deletion-cost.md)

## Exact pixel experiment

**COMPUTED.** On a union of square cells of side \(1/m\) in \(\mathbb T^2\), the Haar integral is exactly a rational number of denominator dividing \(16m^4\). For uniform middle and step write each as a cell index plus a fractional cell coordinate. In each axis the bits recording a crossing at either endpoint have all four joint values with probability \(1/4\): the two diagonals divide the unit square for the two fractional coordinates into four equal triangles. This gives a finite exact integral, including cell-boundary carries. An independent implementation fixes the two endpoints and enumerates the inverse-doubling branches instead.

Exhausting all 65,536 windows on the \(4\times4\) grid gives minimum mass \(480/4096=15/128\) among the 12,870 windows of area \(1/2\). Exactly 176 attain it. Both implementations agree for every window on grids of sides 2, 3 and 4. These are optima at the specified resolutions. [Middle-and-step implementation](../work/phase20_pixel_progressions.py) · [Endpoint implementation](../work/phase20_pixel_endpoints.py) · [Exact counts](../work/phase20_pixel_endpoints.log)

