# Three seams in the sumset of the joint tile

**COMPUTED.** Let $S$ be the physical three-tag set called [JointCornerMass.witness](JointCornerMass.lean), with parameters $L=153/265$, $\delta=35/702$, notch $1/365$ and crop $9/848$. In the torus $\mathbb T^2$, the entire complement of $S+S$ is the union of three line segments. Put $e=10^{-12}$, $A=209/265$, and $R=37801900001358019/2716038000000000000$.

| Segment | Equation | Range |
|---|---|---|
| Horizontal | $y=0$ | $1/2\le x\le A+R/2$ |
| Vertical | $x=1/2$ | $1-2e\le y\le1$ |
| Sloping | $2x+y=1+2A+R$ | $A+R/2\le x\le A+3R/4$ |

The endpoints at $y=1$ and $y=0$ are identified. The horizontal segment runs to $x=0.79563826058\ldots$ and the sloping segment ends at $x=0.79911776823\ldots$. Every other point is the sum of two distinct occupied sites. Consequently a new layer of positive area cannot be placed anywhere under the rule that old endpoints never have a new midpoint. The same obstruction applies after adding a fourth tag to $S$. [Exact checker](../work/phase37_seams.py) · [Transcript](../work/phase37_seams.log)

### Verifying both inclusions

**PROVED ON PAPER.** The six reciprocal sectors have a concave lower boundary $mx+b-g/(x+p)$ for $g\ge0$ and $x+p>0$. A tangent to that boundary gives a polygon inside the sector. Take one such polygon per sector, the seven affine polygons, and the three new lifted polygons. Open vertical cuts dividing an affine polygon into trapezoids remove finitely many lines. They preserve the interior of each polygon sum. Indeed any point of the sum of two open polygons has an open set of possible first endpoints; one may avoid the cuts for both endpoints and the finitely many choices where the endpoints coincide modulo the torus.

**COMPUTED.** After integer translation, 220 of the resulting open sum polygons can meet the closed unit square. An exact linear-arithmetic check covers everything off the three supporting lines. Restricting each polygon to each line reduces the remaining check to subtraction of open rational intervals; the surviving closed intervals are exactly those in the table. A second check uses the actual nonlinear inequalities for the six reciprocal sectors, including their half-open abscissa convention. It asks if two points of the three-tag set can sum to any point of the three segments. For each segment and each of the four possible coordinate carries the answer is UNSAT. A separate rational polygon-subtraction calculation verifies the full-measure conclusion without a solver. [Checker](../work/phase37_seams.py)

### The tempting trade along the long horizontal segment

**PROVED ON PAPER.** Remove the bottom strip $0<y<t$ from the lower old polygon $P_0$. For $5\cdot10^{-8}\le t\le1/100$ its physical area is $(1-L)t+t^2/2$, since its horizontal sections are $(L-y,1)$. Consider filling three fixed tags over $I\times(0,2t)$ in doubled coordinates, where $I\subset[1/2,A+R/2]$ is one interval. The gross physical gain is at most $3|I|t/2$. Positive net gain therefore requires $|I|>2(1-L)/3=224/795$. Every interval this long inside the seam contains all three abscissae $13/25,7/10,77/100$.

**PROVED ON PAPER, COMPUTED.** None of the four choices of three fixed tags admits a squared-chord height placing every added point above the retained old points. The table lists two proposed new physical sites by their tag, doubled $x$ coordinate, and doubled $y$ coordinate in units of $t$. For each pair $(u,v)$, both $p=2v-u$ and $q=2u-v$ modulo one are retained old sites. This gives a two-row cycle.

| Tags | First site $(x,y/t)$ | Second site $(x,y/t)$ | Old partners $p,q$ |
|---|---|---|---|
| 01, 11 | $(13/25,1/4)$ | $(77/100,7/4)$ | $(51/100,1/2+13t/8)$, $(127/200,1/2-5t/8)$ |
| 01, 10 | $(13/25,7/4)$ | $(77/100,1/4)$ | $(51/100,1/2-5t/8)$, $(127/200,13t/8)$ |
| 10, 11 | $(13/25,1/4)$ | $(7/10,7/4)$ | $(47/50,13t/8)$, $(67/100,1/2-5t/8)$ |

Every triple of tags contains one of the listed pairs. The chord inequalities imply $2h(v)<h(p)+h(u)$ and $2h(u)<h(q)+h(v)$, hence $h(u)+h(v)<h(p)+h(q)$. Each old partner satisfies its defining polygon inequalities with strict slack throughout the stated range of $t$. Each listed pair persists under sufficiently small perturbations of both base points. The obstruction also survives deletion of null sets from these open test rectangles. [Rational parameter checker](../work/phase37_seams_cycles.py) · [Transcript](../work/phase37_seams_cycles.log)

The sumset classification treats the fixed tile. The two-row certificate for the modified tile uses a common upper height level, three fixed tags, and a rectangular new base. The calculation leaves open trades with tag supports varying across the seam or with old and new heights interleaved.
