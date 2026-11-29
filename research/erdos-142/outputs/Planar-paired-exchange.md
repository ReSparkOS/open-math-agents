# Rigidity of semicircle selectors and the full paired-exchange barrier

**PROVED ON PAPER.** Suppose \(E\subset\mathbb T=\mathbb R/\mathbb Z\) is measurable and selects exactly one of \(x,x+1/2\) for almost every \(x\). If a real height on \(E\) obeys strict midpoint convexity whenever two endpoints are distinct, then \(E\) is a single semicircle up to a null set. The [bounded-variation argument at half density](Circle-arc-classification.md) first gives a finite union of arcs up to null sets, without any boundary assumption. The proof below produces a single finite obstruction on a translated grid for every nonsemicircle among those arc selectors. The converse holds for the ordinary open semicircle with a strictly convex height in interval coordinates.

**PROVED ON PAPER, rational cells.** Let \(N\) be even and suppose \(U\) is a half-density antipodal selector made up of \(N\) equal grid cells, ignoring boundaries. Write \(k\) for the number of occupied runs in cyclic order. Set

\[
c_r=N\,|U\cap(r/N-U)| .
\]

These are nonnegative integers because the reflection permutes the coarse cells. If \(c_r=0\), then \(r/N-U=U^c\) up to cell boundaries, because both sets have half the total length. Thus \(c_{r+1}=c_{r-1}=k\). Translating the complement by a single cell exposes exactly one occupied cell from each run.

Sample the refined \(2N\)-grid at \(p_j=(j+1/2)/(2N)\) for \(0\le j<2N\). For each center \(p_j\) the number of sampled endpoint choices \(x\) with \(x,2p_j-x\in U\) is exactly

\[
c_j+c_{j+1}.
\]

Indeed \(2p_j=(j+1/2)/N\), and the reflected overlap is a union of refined cells with exactly one sampled point in each. As a function of its reflection parameter the overlap is affine between successive coarse knots \(r/N\), since all boundary positions are on the coarse grid. Multiplying its value at the middle by \(2N\) gives the displayed count.

If both counts on the right are positive, their sum is at least 2. If one vanishes, its neighbor is \(k\). Thus when \(k\ge2\) there are at least two endpoint choices for **every** sampled center. The only fixed choices under \(x\mapsto 2p_j-x\) are \(p_j,p_j+1/2\), and exactly one of these lies in the selector. Every occupied center therefore has two distinct occupied endpoints. Choosing a point of maximal height on this finite set contradicts its strict midpoint inequality.

**PROVED ON PAPER, real endpoints and null sets.** Replace \(E\) up to null sets by the union of its maximal open arcs. Its finite boundary set is antipodally invariant, and opposite components and gaps match. There exist arbitrarily large even \(N\) for which every boundary point has distance \(<1/(8N)\) from an integer multiple of \(1/N\). This is simultaneous Dirichlet approximation applied to twice the boundary coordinates, taking \(N=2n\); if the resulting denominators are bounded one is an exact period and its multiples work. Choose \(N\) sufficiently large to preserve the order of all boundary points. Rounding to the nearest coarse boundary preserves the antipodal relation and the number of runs. Every refined sample site above is at least \(1/(4N)\) from a coarse boundary, so the original arcs and the rounded selector agree on all sampled sites. A sufficiently small common translation keeps all these incidences unchanged and, by avoiding finitely many translates of a null set, also makes them hold for \(E\). The complete finite core from the rational-cell proof rules out \(k\ge2\).

**COMPUTED.** [The standalone direct referee](../work/phase3_patch_selector_referee.py) checks ordinary cyclic pairs on the refined grid and has no dependency on the overlap proof or any external package. It exhausts all antipodal selectors on even coarse sides 4 through 20 and verifies a finite core for all 1,936 nonsemicircles. A supplied binary word of any even length can be checked individually if opposite bits are complementary.

## Application to planar lift exchanges

**PROVED ON PAPER.** In the folded \((a,b)\)-coordinates of \(T_\varepsilon\), let \(H\) be **any** measurable subset of \(a,b>0,\ a+b<1/6\). Over \(H\) delete the old \(11\) lift and add both \(00\) and \(10\); keep every other membership fixed up to null sets. This exchange is inadmissible whenever \(H\) has positive area. The bounded-variation argument removes any boundary or slice-regularity hypothesis. The heights can vary freely. The result concerns this particular two-for-one exchange; other lift patterns may survive. [Published polygons](https://arxiv.org/html/2406.12290v1#S4)

**PROVED ON PAPER.** Use coordinates \(a,\tau=1/6-a-b\), so the domain is \(a,\tau>0,\ a+\tau<1/6\). At fixed \(a\), the old section on \(x=1/2+a\) is \(y_0<y<y_0+1/2\) with \(y_0=1/6-a\). All changes on this vertical swap the occupied point \(y_0+1/2-\tau\) for its antipodal mate \(y_0-\tau\), for \(\tau\) in the selected section. Thus the section stays an antipodal selector, and by the theorem it must stay a semicircle. Relative to \(y_0\), no points are removed from \((0,1/3)\), and additions occur only in \((5/6,1)\). A single semicircle with these restrictions must be \((-s,1/2-s)\bmod1\), \(0\le s\le1/6\). This forces the selected \(\tau\)'s to form the initial interval \((0,s)\) up to null sets.

At fixed \(\tau\), the old section on \(x+y=1/6-\tau\pmod1\) is \(1/2<x<1\). Its changes remove \(x=1/2+a\) and add \(x=a\); the extra \(10\) lift belongs to a different diagonal, with sum at least \(1/2\). In coordinates \(1-x\) the flips have exactly the same form as in the vertical argument. Thus at almost every fixed \(\tau\) the selected \(a\)'s form an initial interval as well.

**PROVED ON PAPER.** If \(H\) has positive area, choose a typical \(\tau_0>0\) for which the section is a positive initial interval \((0,A_0)\). By Fubini we may also ensure that for almost every \(a\) in this interval, the initial-interval representative of its vertical section contains \(\tau_0\). Hence the rectangle \((0,A_0)\times(0,\tau_0)\) is contained in \(H\) up to a null set. For \(0<d<\min(A_0,\tau_0,1/6)\), the horizontal line \(y=1/6-d\) meets that rectangle at all \(0<a<d\), with \(\tau=d-a\). This holds up to length zero for almost every such \(d\). The original occupied segment on that horizontal is \(1/2+d<x<1\), of length \(1/2-d\). The exchanges add both \(x=a\) and \(x=1/2+a\) for \(0<a<d\) and remove nothing on the low horizontal. The resulting length is at least \(1/2+d\), contradicting the circle bound. This proves the barrier.

**PROVED ON PAPER.** Neither result requires a cap on the height. [The quantitative reflected-overlap bound](Circle-reflection-obstruction.md) also provides explicit lower bounds on how much length an admissible subset must remove from some of the resulting footprints.

~~~sh
python work/phase3_patch_selector_referee.py
python work/phase3_patch_selector_referee.py 110010001101
~~~
