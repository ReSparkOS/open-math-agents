# A sharp three-fifths ceiling without height ordering

**PROVED ON PAPER.** Fix the three old polygons and both full one-bit sheets of the [three-fifths construction](Thirds-cut-hierarchical-ceiling.md). The zero tag may occupy any measurable subset of their common new footprint. Assume a bounded real height paying the squared distance between the ordinary physical endpoints on every modular midpoint triple. For \(0\le\varepsilon\le1/100,\ 0\le\eta\le1/20,\ 0\le\kappa\le1/20\), the total area is at most

    181/800 + (9/100) log(6/5) + (6/25) log(5/4).

This supremum is approached at positive trims by the three-fifths construction. No ordering of old and new heights is required. The argument below uses the uniform squared-chord gain. Merely strict gains on individual triples can tend to zero along a sequence.

## Where the old height can peak

**PROVED ON PAPER.** Let \(M=\sup_P H\), where \(P\) denotes the old set. The height is bounded and midpoint convex on each open old polygon, hence convex there. A sequence \(y_j\) approaches a single vertex \(v\) with \(H(y_j)\to M\). Indeed, exhaust each polygon by closed homothetic contractions about an interior point. Convexity bounds the height everywhere in each contraction by the maximum of its vertex values. Pass to a subsequence choosing one polygon and one vertex.

If two separated interior old points sum to \(2v\) modulo one, this peak is impossible. Hold their first endpoint fixed and translate their second by \(2(y_j-v)\). The endpoints remain old while their squared chord stays bounded away from zero. The following pairs give such exclusions; \(t\) is either 0 or \(\varepsilon\).

| \(2v\) modulo one | First endpoint | Second endpoint |
|---|---|---|
| \((0,1/5+2t)\) | \((3/5,9/20)\) | \((2/5,3/4+2t)\) |
| \((0,0)\) | \((3/5,1/4)\) | \((2/5,3/4)\) |
| \((1/5+2t,0)\) | \((4/5,1/4)\) | \((2/5+2t,3/4)\) |
| \((4/5,2/5+2\varepsilon)\) | \((19/20,1/5)\) | \((17/20,1/5+2\varepsilon)\) |

Two more vertices require endpoints on the varying level \(s_j=y_{j,1}+y_{j,2}\), which approaches \(6/5\) from below. For \(v=(3/10+\varepsilon,9/10-\varepsilon)\), choose first coordinates \(3/4\) and \(2y_{j,1}+1-3/4\). Both points lie in the upper-right polygon for large \(j\). For \(v=(7/10,1/2)\), choose \(9/20\) and \(2y_{j,1}-9/20\). These points lie in the upper-left and upper-right polygons respectively. Complete the points to level \(s_j\). Their modular midpoint is \(y_j\) and their first coordinates stay a definite distance apart.

These cases exhaust the list of vertices except

    v = (1,1/5) or (1/2,7/10),       2v = W = (0,2/5) modulo one.

Both vertices approach the supremum of the usual old squared-level plus folded-coordinate height: take points in their respective upper polygons with sum tending to \(6/5\) and first coordinate tending to the vertex from the left.

## Reflected old partners

**PROVED ON PAPER.** At a retained zero base \(q=(a,n)\), put \(b=3/5-a-n\). Both tags 00 and 01 have first coordinate \((1-a)/2\). In either case the reflected point \(W-\operatorname{lift}(q,t)\) modulo one has first coordinate \((1+a)/2\). If it lies inside an old polygon, replacing \(W\) by \(2y_j\) gives actual old middles and old partners. The ordinary horizontal chord tends to \(a>0\); hence this tag's height is at least \(M+a^2\). Repeated endpoints force all available tags of the same base to have the same height.

| Condition | Tag | Reflected second coordinate | Reflected level and old polygon |
|---|---|---|---|
| \(n>1/5\) | 01 | \(2/5+b/2\) | \(6/5-n/2\), lower |
| \(n<1/5,\ b>1/5\) | 00 | \(b/2-1/10\) | \(7/10-n/2\), lower |
| \(n<1/5-2\varepsilon,\ b<1/5\) | 01 | \(2/5+b/2\) | \(6/5-n/2\), upper-right |

The exceptional band is \(1/5-2\varepsilon\le n\le1/5,\ 0<b\le1/5\), apart from lines of zero area.

## From the peak to the ceiling

**PROVED ON PAPER.** The [return-triangle proof](Thirds-cut-hierarchical-ceiling.md) applies pointwise to \(J=H_{\rm new}-M\), with no restriction on its sign. Every mixed return gives \(J(m)\le J(e)/2\). If \(J(q)>0\), the rank is at most \(J(q)/2\) at every descendant used in the proof, including descendants with negative rank. Convexity therefore precludes a triangle of these descendants that strictly contains \(q\). Every retained zero site excluded by that triangle must have height at most \(M\).

The reflected partners contradict this conclusion throughout the table. The physical zero area of its exceptional band is at most \((2\varepsilon)(1/5)/4=\varepsilon/10\). The coordinates \((b,n)\) have unit Jacobian relative to \((a,n)\). The missing old upper-right divider region alone has area \(2\varepsilon/5-\varepsilon^2/2\), obtained by integrating \(3/2-s\) from \(11/10\) to \(11/10+\varepsilon\). This pays for the whole band. The earlier argument already charged the new-sheet trims against missing one-bit area, so this old-area saving is available in full.

**COMPUTED.** The [exact verifier](../work/phase22_thirds_old_peaks.py) checks the vertices of the old polygons, the four interior old-pair families, the two top-face witnesses and the reflected old partners.
