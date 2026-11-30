# Two pairs of midpoint rows impose an area cost on old-point deletions

**PROVED ON PAPER.** In the planar strip construction, suppose both mandatory one-bit sheets are kept throughout the strip. Arbitrarily many old points may be deleted from either the lower or upper polygons, and arbitrary \(00\) and \(11\) patches may be added. Each remaining new point must have height at least every remaining old point. In the following two explicit regions, the total physical area of optional points installed is at most the total area removed from the old lower and upper-right polygons. Old upper-left removals make no contribution to this bound. The inequality applies to measurable deletions and additions of any shape. [Strip definitions](Critical-cut-optimum-for-the-two-score-family.md)

Write \(L=3-2c,\ D=2c-7/3,\ n=L-a-b\), with \(5/4\le c\le31/24\), \(a,b>0,\ \eta<n<h\le L-1/6\). For tag \(00\) put \(t=a,v=b\); for \(11\) put \(t=b,v=a\). The charged region on the corresponding sheet is
\[
 n<t,\qquad n+t<h,\qquad t-n<D-2\epsilon,\qquad t-v<1/3 .
\]
If \(E_{00},E_{11}\) are the actual physical subsets installed in these respective regions, and \(D_L,D_R\) are the deleted physical subsets of the old lower and upper-right polygons, then
\[
                |E_{00}|+|E_{11}|\ \le\ |D_L|+|D_R|.
\]

**PROVED ON PAPER.** At an optional base \((a,b)\), denote its optional lift by \(q\) and its mandatory \(10\) lift by \(u\). For small \(\lambda>0\) choose an auxiliary mandatory \(10\) point \(r\) at the following base. Two old partners \(p,p'\) give the modular rows \(p+q=2r,\ p'+r=2u\) on the torus.

| Optional tag | Base of \(r\) | \(p\), lower | \(p'\), upper right |
|---|---|---|---|
| \(00\) | \((\lambda,b)\) | \((1/2+a/2-\lambda,1/2-b/2)\) | \((1-a+\lambda/2,1/2-b/2)\) |
| \(11\) | \((a,\lambda)\) | \((1-a/2,b/2-\lambda)\) | \((1-a/2,1/2-b+\lambda/2)\) |

In either case the middle level is \(m=n+t-\lambda\). The strict conditions give \(\eta<m<h,\ 0<m-2n<D-2\epsilon\) for all sufficiently small \(\lambda\). The lower partner is strictly inside the unit square and its sum is \(1+(t-v)/2-\lambda\), strictly between \(2/3\) and \(7/6\). The upper-right partner has sum \(c+n-m/2\), strictly between \(7/6+\epsilon\) and \(c\). The table also gives the required coordinate half-intervals. Thus both partners would have been old before any deletion.

The two lifts at the original base have the same height because each is a modular middle of the other's repeated endpoint. With both partners retained, the first row forces \(H(q)>H(r)\), while the second forces \(H(r)>H(u)=H(q)\). This uses the positive ordinary squared chord of each pair of distinct endpoints and the old/new height ordering. At least one of \(p,p'\) was deleted.

At fixed \(\lambda\), measure is taken on the physical optional sheet, whose area is one quarter of base area. On each tag the map \(q\mapsto p\) preserves physical area. The \(00\) image lies at first coordinate below \(3/4\); the \(11\) image is above \(3/4\). The two lower-partner images are disjoint, so the total optional area accounted for by deleted lower partners is at most \(|D_L|\). On each tag \(q\mapsto p'\) doubles physical area. The two upper-right images may overlap, so their combined optional area is at most \(2|D_R|/2=|D_R|\). These bounds apply to the points for which the table is valid at this \(\lambda\). Along any positive sequence \(\lambda\downarrow0\), their indicators tend pointwise to one on the charged regions. Bounded convergence gives the asserted inequality.

**COMPUTED.** With vanishing trims and the largest strip, the charged regions on the two sheets together have physical area \(1/96\) at cut \(5/4\) and \(1/128\) at cut \(31/24\). The rational referee clips the region from its half-plane description, computes the positive-trim areas as well, and checks the two actual torus rows for each tag at rational interior points. This isolates where a profitable deletion search must earn its net gain; it does not bound gain earned elsewhere. [Reproduction script](../work/phase16_old_deletion_cost.py)

