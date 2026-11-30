# An area charge for arbitrary old-polygon deletions at the critical cut

**PROVED ON PAPER.** Fix the critical construction with c=31/24, L=5/12, h=1/4 and d=L−h. Keep both one-bit sheets throughout the open strip a,b>0, η<n=L−a−b<h, with 0≤η<h. Delete an arbitrary measurable subset D of the three old polygons. Use any positive maximum of the two perspective ranks from the [construction](Critical-cut-optimum-for-the-two-score-family.md), with C≥L−η and a nonnegative shift in the second denominator. Whenever a zero endpoint and an old endpoint have a new middle, require the endpoint rank to exceed the middle rank. Then the total physical area is at most 77/288+(5/96)log(5/3). This admits arbitrary simultaneous old deletions and any measurable choice of the zero sheet. The one-bit sheets, original strip placement and rank geometry are hypotheses.

Put K=L−η and γ=c−1/2. The physical zero sheet has area one quarter of its (a,n) area. An endpoint (a,n) and a one-bit middle (A,m) have an old partner with coordinates

    x=1/2+a/2−A,   s=x+y=γ+m−n/2.

Indeed, writing b=L−a−n and B=L−A−m gives y=1/2+b/2−B. The corresponding coordinatewise modular midpoint equality follows by doubling the one-bit middle. If A<a/2 and n≤m≤h, this partner is in the open old lower polygon for interior or limiting strip points. Its coordinates are between 0 and 1, and 2/3<γ+n/2≤s≤γ+h<7/6.

On a ray (a,n)=(1−z)(K,0)+z(A,m), with 0<z<1, one has n=zm, C−a≥z(C−A), and b=zB+(1−z)η. Both perspective ranks at the endpoint are at most z times their values at the middle, including after taking their maximum. The proof works for any continuous positive rank with this ray inequality and continuous extension to the relative interiors of the two edges used below.

Set U=min(a/2,d). Charge every installed endpoint satisfying n<h(K−a)/(K−U). The equality curve has zero area. Follow its ray backwards to the first of the left and top edges. The boundary between the two cases is n₀=h(K−a)/K.

| Region | Limiting middle | Absolute Jacobian of (a,n)↦(x,s) |
|---|---|---|
| n<n₀ | A=0, m=nK/(K−a) | (K/(K−a)−1/2)/2 |
| n>n₀ | m=h, A=K−h(K−a)/n | (h/n−1/2)/2 |

Each map is injective and each Jacobian is at least 1/4. In the top case, 0<A<U gives A<d and A<a/2. In the left case n<m<h. Their images are disjoint. Writing u=x−1/2, the left image lies below the line s=γ+h/2+(h/K)u and the top image above it. For the latter, the excess over this line is (n−n₀)(h/n−1/2).

Although the limiting middle is on an open edge, the old partner is forced into D up to a null set. For each individual charged endpoint the limiting comparison is strict, since z<1 and the rank is positive. All middles on the inside of the edge in a sufficiently small neighborhood therefore violate the required comparison. Their old partners fill a half-neighborhood of the limiting partner: the map (A,m)↦(x,s) has determinant −1 and the old partner is interior to the lower polygon. The limiting partner cannot be a density point of the complement of D. The density theorem, injectivity and the two Jacobians now show that the physical area charged is at most the physical area of D in the lower polygon.

It remains to bound the uncharged endpoints. At η=0 their condition is n≥h(L−a)/(L−U), exactly the limiting zero-sheet envelope. For η>0 its threshold decreases by at most η, since

    h(L−a)/(L−U) − h(K−a)/(K−U)
      = η · [h/(L−U)] · [(a−U)/(K−U)] ≤ η.

Thus the extra uncharged doubled-base area is at most Lη. Removing the interval 0<n≤η from both one-bit sheets costs (2Lη−η²)/4 in physical area, at least Lη/4. The zero-trim old-plus-odd base area is 7/24, and integrating the zero-trim envelope gives the stated total. [Original envelope integral](Critical-cut-optimum-for-the-two-score-family.md)

**COMPUTED.** The rational referee checks the two maps, modular midpoint coordinates, old polygon membership, Jacobians, disjointness and score contractions at side 72 and four trims. It finds 297, 269, 115 and 8 chargeable sampled endpoints at trims 0, 1/64, 1/12 and 1/5 respectively, after omitting equality curves. [Reproduction script](../work/phase19_old_deletion_charge.py)
