# Arbitrary deletions cannot produce a record through a boxed sumset hole of the EHPS tile

**PROVED ON PAPER + COMPUTED.** Let T be the limiting planar EHPS tile of area 7/24. Remove any measurable D, put P = T ∖ D, and suppose V is a measurable hole disjoint from P+P in the two-torus. If V lies in an ordinary coordinate box of sides at most 1/2, then

    |P|/2 + |V|/6 ≤ 5/32.

If the two intervals of the box may wrap in the torus, the upper bound is 181/1152. Both lie below (7/24)^(3/2). This rules out a record for the shortened-interval construction based on any subset of T, including every positive trim. The result bounds that construction’s volume, without deciding whether some deletion can exceed the product 7/48. [The shortened-interval construction](Shortened-interval-gluing.md)

**PROVED ON PAPER.** Write k(w) for the number of points of T with double w. Every self-pair at w in V must be removed, so that

    |D| ≥ (1/4) ∫_V k(w) dw.

Indeed doubling on each half-square multiplies area by four. The four half-squares cover the torus up to their boundaries, and the inverse branches have disjoint interiors. All exceptional polygon and box boundaries have area zero. The limiting tile may include or exclude these lines without affecting the proof.

**COMPUTED.** Up to area zero, k=0 only in the triangle K with vertices (5/6,1), (1,5/6), (1,1), of area 1/72. This follows by subtracting the four wrapped doubles of each EHPS polygon from the unit square. The exact checker below verifies the subtraction and the areas used in both arguments.

## Ordinary boxes

**PROVED ON PAPER.** Enlarge the containing box to a half-by-half box B inside the unit square. For w outside K at least one lift must be deleted. Where k≥2, the contribution of w to |V|−3|D| is nonpositive. Thus

    |V|−3|D| ≤ ∫_B max(1−3k(w)/4,0) dw.

If B avoids K up to area zero, the integral is at most |B|/4 = 1/16. Otherwise both upper coordinates of B exceed 5/6 and its lower coordinates are at most 1/2. It therefore contains the open square (1/2,5/6)². Within that square the polygon R defined by u+v>4/3 and 2u+v>2 has area 7/144. Each of (u/2,(v+1)/2) and ((u+1)/2,v/2) belongs to T on R, so k≥2 there. The integral in this case is at most 1/16 + 3|K|/4 − |R|/4 = 35/576 < 1/16. Adding (|V|−3|D|)/6 to 7/48 proves the bound.

## Boxes that wrap around the torus

**PROVED ON PAPER.** Write w=(u,v) in ordinary representatives. Inside K consider E defined by 2(1−u)+(1−v)<1/6. Its area is 1/144. For each w in E set a=(v−5/6)/2 and take

    p=((u−a)/2,(v+1/2)/2),     q=((u+a)/2,(v−1/2)/2).

The left upper EHPS polygon contains p and the lower right polygon contains q. One checks this by substitution in their affine inequalities, or by mapping the three vertices of E as in the checker. The images of the open triangle are open since both affine maps have determinant 1/4. Their first coordinates lie on opposite sides of 1/2. Their sum is w and both doubled vertical coordinates equal v+1/2 modulo one.

**PROVED ON PAPER.** If w lies in V∩E then p or q must be deleted. Those deletions cost at least |V∩E|/4, since both maps are injective with determinant 1/4 and their images are disjoint. They are additional to all self-lift deletions already charged on V. Indeed if the vertical projection of V lies in a circular interval J of length at most 1/2, then 2p and 2q have vertical coordinate in J+1/2, outside J except at its endpoints. It follows that

    |D| ≥ (|V|−|V∩(K ∖ E)|)/4.
    |V|−3|D| ≤ |V|/4 + 3|K ∖ E|/4 ≤ 13/192.

The wrapping-box result follows upon dividing by six and adding 7/48. Its proof also applies to any measurable V of area at most 1/4 whose vertical projection lies in a semicircle. The difference (7/24)³ − (181/1152)² is 167/1327104.

**COMPUTED.** Run the following exact rational verifier with standard Python from the research directory. [Verification script](../work/phase9_transport.py) · [Polygon primitives](../work/torus_polygons.py)

    python work/phase9_transport.py
