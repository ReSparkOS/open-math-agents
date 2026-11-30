# Integer torus visits in differences of nested convex sets

**PROVED ON PAPER.** This sharpens the pooled-window barrier from smooth heights to arbitrary convex holes. Fix a planar support of area \(0<\theta<1\) partitioned, up to boundaries of measure zero, into \(C\) disjoint-interior convex pieces. In every chart of its \(k\)-fold product, take up to \(J\) sets \(O_i\setminus K_i\), where \(K_i\subseteq O_i\) are convex physical sets in that chart. Shapes may differ across charts. Let \(U\) be their union and put \(D=2k\), \(k\ge1\). If the full mask of visits to \(U\) along a fixed torus slope in \([0,N)\) is progression-free for Haar-almost every starting offset, then
\[
\boxed{\quad |U|\le C_{\theta,C}\,J(D+1)^3\theta^k N^{-2/(D+1)}.\quad} \tag{1}
\]

Any interval cut from a quasiconvex height on a convex chart has this form: both the upper sublevel and the excluded lower sublevel are convex. No differentiability, modulus of convexity, or shared height is needed. If \(\log_2J=o(\sqrt{\log N})\), (1) implies log-density loss at least \((2\sqrt{\log_2(1/\theta)}-o(1))\sqrt{\log_2N}\), uniformly over \(k\). Indeed near that scale \(|U|\le\theta^k\) forces \(k=O(\sqrt{\log N})\); apply arithmetic-geometric mean to \((k+1/2)\log_2(1/\theta)+(\log_2N)/(k+1/2)\). This matches the leading single-slab coefficient where a globally admissible modular height is available. The bound applies to actual orbit progressions and allows every genuine extra step prohibition coming from a gap in a distance spectrum.

## A circumscribed polytope estimate

Let \(K\subset\mathbb R^D\) be a bounded convex set with nonempty interior. Work with its closure. After an invertible affine change of variables one has \(B\subseteq K\subseteq R B\) for the unit Euclidean ball \(B\) and \(R=2D(D+1)\). To see this without an ellipsoid theorem, choose a maximum-volume simplex inscribed in \(K\), send one vertex to zero and the others to the standard basis. Replacing the \(i\)-th nonzero vertex by any \(x\in K\) multiplies the absolute volume by \(|x_i|\), so \(K\subset[-1,1]^D\). The standard simplex contains the ball of radius \(1/[(D+1)\sqrt D]\) about its barycentre, and the cube lies within distance \(2\sqrt D\) of that centre. Translate and rescale. Relative volumes and numbers of facets are affine invariant.

Pick \(0<r\le1\). A maximal \(r\)-separated set on the unit sphere is an \(r\)-net with at most \(2D(3/r)^{D-1}\) points. Indeed, the disjoint radius-\(r/2\) balls fit in the shell of radii \(1-r/2\) and \(1+r/2\). The difference of their \(D\)-th powers is at most \(Dr(1+r/2)^{D-1}\). Scale the net to the sphere of radius \(2R\); its spacing is now \(h=2Rr\). At every net point \(z_i\), take \(x_i\) to be the closest point of \(K\), and intersect the supporting halfspaces of \(K\) with outward unit normals \(u_i=(z_i-x_i)/|z_i-x_i|\). Write \(P\) for this intersection.

For \(y\in P\setminus K\), project to \(x\in K\), write \(y=x+t u\) with \(t>0\), and extend the ray to \(z=x+\lambda u\) on the sphere of radius \(2R\). Then \(\lambda\ge R\) and \(x\) remains the closest point to \(z\). Choose \(z_i\) within \(h\) of \(z\). Projection onto a closed convex set is nonexpansive: its two supporting inequalities give \(|x-x_i|^2\le (x-x_i)\cdot(z-z_i)\). Hence \(|x-x_i|\le h\) and \(|u_i-u|\le 4h/R\) by the triangle inequality for normalized vectors. For \(r\le1/16\) this gives \(u_i\cdot u\ge1/2\). Using \(y\in P\) and \(u\cdot(x_i-x)\le0\) now gives
\[
 t(u_i\cdot u)\le u_i\cdot(x_i-x)\le |u_i-u|\,|x_i-x|\le4h^2/R.
\]
Thus \(K\subseteq P\subseteq K+32Rr^2 B\subseteq(1+32Rr^2)K\). When \(32DRr^2\le1\), the volume excess is at most \(64DRr^2|K|\), since \(e^t-1\le2t\) for \(0\le t\le1\). This proves the required quadratic approximation rate and explicit dimension dependence.

## Counting actual integer rows

Fix \(r\le1/16\) with \(32DRr^2\le1\). For each nested pair, choose its polytope \(P_i\). The part of \(O_i\) outside \(P_i\) has a cover by at most \(2D(3/r)^{D-1}\) convex patches inside \(U\): intersect \(O_i\) with each strict exterior supporting halfspace. The remaining points of the difference lie in \(P_i\setminus K_i\), of volume at most \(64DRr^2|K_i|\). Convex sets of empty interior and all boundaries have zero Haar measure and may be removed for a fixed finite mask; an inner set of zero volume allows the entire outer set to be used as one convex patch almost everywhere.

Every convex patch inside a progression-free visit mask contains at most \(2^{D+1}\) visiting indices, counting time parity and all \(D\) winding parities. This counting step holds at every offset where the mask is a cap; it is already checked in Lean. Averaging both parts over offsets yields
\[
 |U|\le J\left[64DRr^2\,\theta^k+
 \frac{2^{D+1} C^k\cdot 2D\cdot(3/r)^{D-1}}N\right]. \tag{2}
\]
For the first term, the volume of every inner set is at most that of its chart, and the chart volumes sum to \(\theta^k\). [Convex visit bound](ConvexBohrMidpoints.lean)

Put \(q=\theta^k\), \(K_0=2^{D+2}D\,3^{D-1}C^k\) and choose \(r=(K_0/(Nq))^{1/(D+1)}\). If the two smallness conditions hold, the terms in (2) are at most \(J(64DR+1)q r^2\) together. Moreover \((K_0/q)^{2/(D+1)}\) is bounded solely in terms of \(C,\theta\), since \(D=2k\). This proves (1). If either smallness condition fails, \(q\le(256+32DR)qr^2\); then \(|U|\le q\) gives the same conclusion. Here \(DR=O((D+1)^3)\).

For any fixed masks and a measurable set of successful offsets of probability \(g>0\), the same decomposition bounds their conditional expected output density by (2) with its collar term divided by \(g\). This concerns the retained output on those offsets. The relative-volume bound alone does not control learned collars selected after seeing a sample. The companion smooth-height theorem handles adaptive bands on random orbit samples by a separate score-discrepancy argument. [Adaptive pooled-window result](Pooled-height-windows-and-actual-integer-progressions.md)

## Windows chosen from the data for a fixed quasiconvex score

**PROVED ON PAPER, independent referee extension.** Let the lower and upper boundaries come from a single fixed measurable score whose strict sublevels are convex on each chart; take half-open intervals. The score may be chosen from a prefixed finite menu. Convexity holds for all its strict sublevels simultaneously, pointwise on the charts or after changing one fixed null set. The following argument precomputes the approximation sets before any data arrive. Write \(q=\theta^k\), take \(B_0\) positive integer buckets, and, for each potential lower threshold \(s\), put \(E_s=\{h<s\}\) inside the support. Bucket the thresholds by \(|E_s|/q\) in intervals of length \(1/B_0\), with the last bucket including 1. In nonempty bucket \(j\) let \(E_j^+\) and \(E_j^-\) be the union and intersection of its nested strict sublevels. Both are measurable: use countable cofinal and coinitial thresholds in each nonempty bucket, including an endpoint when it is attained. Their restrictions are convex on each chart. The gaps \(G_j=E_j^+\setminus E_j^-\) are pairwise disjoint and each has mass at most \(q/B_0\), even at atoms.

Build the above outer polytope around the closure of \(E_j^+\) on each full-dimensional chart section. Inside the overall support collect the corresponding collar sets, counting only within each chart, into \(A_j\). Thus \(|A_j|\le q\varepsilon_r\), where \(\varepsilon_r=64DRr^2\). All these collars and gaps are fixed. Null boundaries of this finite family may be discarded on Haar samples. On a chart where \(E_j^+\) has zero volume, ignore this fixed null set and use the outer sublevel itself as one deep convex patch.

Whatever lower cut \(s\) is subsequently chosen in bucket \(j\), visits in its height interval belong to a genuine deep convex patch (strict exterior of that bucket's polytope intersected with the upper sublevel) or to \(G_j\cup A_j\). Every such deep patch lies inside the selected interval on its chart. Thus the deterministic count of the facets still holds for the selected windows if the resulting visit mask is progression-free. At most \(J\) distinct bucket indices can be selected, even if their choice depends on the entire sample.

Under independent Haar slope and offset, let \(X(E)\) count visits. Pairwise independence gives \(\operatorname{Var}X(E)\le N|E|\) for every prefixed set. For up to \(J\) selected buckets, the sum of the mean counts of their gaps and collars is at most \(NJq(1/B_0+\varepsilon_r)\). By Cauchy–Schwarz, the \(L^2\) norm of their total positive excess, simultaneously for every data-dependent choice, is at most
\[
 \sqrt{JNq}+\sqrt{JB_0Nq\varepsilon_r}.
\]
Disjointness bounds the sum of the gap masses by \(q\); for collars use the sum bound \(B_0 q\varepsilon_r\). Combining with the deep count reproduces (2), with the additional mean gap term and this fluctuation. With \(T\) candidate orbit samples and \(F\) prefixed scores, the maximum fluctuation has \(L^2\) norm at most \(\sqrt{TF}\) times that expression. No independence between trials is needed. Take \(B_0=\lceil N^{\epsilon/3}\rceil\) when \(TFJ\le N^{1-\epsilon}\), \(\log J=o(\sqrt{\log N})\). In the small-\(r\) case the extra mean and root-mean-square errors divided by \(N\) are polynomially small. In the other case, when the optimized \(r\) exceeds the polytope range, bound all visits by the full support count, with mean \(Nq\) and maximum-trial fluctuation at most \(\sqrt{TFNq}\). This gives the same coefficient bound in mean and with probability tending to one. It applies to learning interval endpoints for prefixed scores, leaving arbitrary learned convex bodies and adversarial deterministic samples outside its scope.

**Scope.** The region selects all visiting integers in it. In the fixed-mask theorem the regions and collars are set before averaging offsets. The learned-window extension instead fixes the candidate scores and all bucket collars. An arbitrary subset of visits or a single adversarial offset can behave differently. The bound rules out a leading coefficient improvement by pooling height intervals with \(\log_2 J=o(\sqrt{\log N})\), at fixed support area and fixed chart complexity. It leaves exponentially many windows on this scale and unrestricted cap constructions open.


**COMPUTED.** A separate rational checker constructs outer supporting polygons from two spherical nets, projects onto all inner edges and verifies containment and relative-area error by exact clipping. Its 128-plane and 192-plane examples have strictly positive relative errors bounded by 285 and 135 millionths, respectively. [Checker](../work/phase32_offsets_convex_collar.py) · [Transcript](../work/phase32_offsets_convex_collar.log)
