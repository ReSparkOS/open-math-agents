# Complementary tags at the critical cut

**PROVED ON PAPER.** Keep the three old polygons at cut c=31/24, both complete one-bit sheets, and allow arbitrary measurable subsets of both additional tags 00 and 11. Use a positive bounded convex rank J on the doubled base, with a common factor κ>1 on each mixed return from a new endpoint to a new middle. The supremum of the resulting planar areas is

    θ* = 77/288 + (5/96) log(5/3).

Either tag alone can approach this value. If 0<η<1/8, any single point on each additional tag is incompatible with the rank condition, even on different fibres. If η≥1/8, even four completely full sheets have total area at most 109/384<7/24. The theorem concerns these full one-bit sheets and this return criterion. A construction that interleaves old and new heights or punctures the one-bit sheets is outside its hypotheses. [Baseline area and positive finite witness](Critical-cut-optimum-for-the-two-score-family.md)

**PROVED ON PAPER.** Write L=5/12, h=1/4, d=L−h=1/6. A base satisfies a,b>0, n=L−a−b and 0<η<n<h. Its physical ij lift is ((1−a+i)/2,(1−b+j)/2). Write (A,B,m) for a middle base. Assume the old trim satisfies 0<ε<1/48. The lower old polygon is x>1/2 with 2/3<x+y<7/6. The upper-right old polygon has x>1/2, y<1/2 and 7/6+ε<x+y<c. In both cases both coordinates are in (0,1).

## An explicit two-row obstruction on 11

**PROVED ON PAPER.** Suppose an 11 endpoint has n≤h−d=1/12. Take s>0 sufficiently small that 16s≤min(a,b,1/48), and put

    A=a/2+2s,    B=b/2−s,    m=(L+n)/2−s.

Then A,B>0 and 2n<m<h, including at n=1/12. Let q denote the given 11 point, u its available 10 lift, and r the 10 lift of (A,B). Both ordinary equalities hold:

    p+q=2r,    p=(1−A+a/2, −B+b/2)=(1−2s,s),
    p′+r=2u,   p′=(1−a+A/2, 1/2−b+B/2).

The first old point is lower. The second is upper right, with level c+n−m/2=7/6+1/48+3n/4+s/2<c. The two rows would give J(q)≥κJ(r)≥κ²J(q), since u and q have the same base. Thus any surviving 11 point has n>1/12 and a+b<2d.

**PROVED ON PAPER.** For such an 11 endpoint the top middle U in (b,n) coordinates is (b/2,h). Indeed, approach it with B=b/2−s, m=h−s, A=d−b/2+2s. The old point (1−A+a/2,−B+b/2) is lower for all small s>0 because a+b<2d. At the top right corner (A,B,m)=(d,0,h), the old point (1−d+a/2,b/2) is strictly lower, again using a<2d. Thus the fixed 11 endpoint returns to all interior middles sufficiently near this corner. Every 00 endpoint likewise returns to all middles sufficiently near the opposite top corner (0,d,h), where its old point tends to (1/2+a/2,1/2−d+b/2).

## Opposite sheets and the two bottom corners

**PROVED ON PAPER.** For m<h/2 the larger of A,B exceeds m, since m<h/2<L/3. Decrease this larger coordinate by m+s, with s>0 sufficiently small, to obtain the base of a 10 endpoint, of level e=2m+s<h. Its old partner for the given 10 middle is (1−A+a_e/2,1/2−B+b_e/2), in the upper-right polygon with level c−s/2. This supplies an incoming row to every middle near either bottom corner if η<h/2. If both even tags occur, the preceding top-corner rows now supply incoming rows near all four corners.

A bounded positive convex function on the open trapezoid has supremum M>0 approached at one of its corners. To see this, contract the closed trapezoid around any interior point by factors increasing to one. The maxima on these compact trapezoids occur at vertices, and they increase to M. Some sequence of maximizing vertices converges to a corner. Every midpoint in that sequence sufficiently near the corner has an incoming row from a new endpoint, forcing J≤M/κ. This contradicts convergence to M. This argument follows the earlier [fourth-lift obstruction](../work/phase10_fourth_barrier.md).

When η≥h/2, every tag has physical area at most ((L−h/2)²−d²)/8. Adding four times this quantity to the untrimmed old area 49/192 gives 109/384.

## Sharp envelope for 11 alone

**PROVED ON PAPER.** From U=(b/2,h) a tag 10 endpoint has limiting old-upper-right middles at half its level. Their b-coordinate runs from B/2 to (L+B)/2 for an endpoint whose own b-coordinate is B. In fact, for a middle at half the endpoint level, b′>B/2 makes the reflected old y<1/2, while b′<(L+B)/2 makes its x<1. The old level tends to c from below; both remaining coordinate bounds follow from L<1/2. Perturb the middle level below the half level to get actual rows. Iterating gives a complete interval of limiting b-coordinates

    [ (b/2)/2ʲ, L−(L−b/2)/2ʲ ]  at level hⱼ=h/2ʲ>η.

For n>2η choose j≥1 with n/2≤hⱼ<n. If n<h(L−b)/(L−b/2), the point (b,n) lies strictly below the chord from U to (L,0). The right endpoint of the displayed interval at hⱼ is strictly to its right, and the left endpoint is strictly to its left. The triangle with vertices U, the right endpoint at hⱼ and the point (b,hⱼ) contains (b,n) in its interior. These vertices can be approximated by actual descendants of the fixed 11 endpoint. Convexity then bounds its own rank by J(q)/κ, impossible. Points on the chord have planar area zero. Thus the possible region above 2η is contained in the reflected 00 envelope

    0<b<2d,      h(L−b)/(L−b/2) ≤ n < min(h,L−b).

The unclassified base band η<n≤min(2η,h) has area at most the missing lower band's area M=Lη−η²/2, by translating levels down by η. The two full one-bit sheets lose 2M in base-area units as compared with η=0. This pays for the entire unclassified band. The reflected envelope has exactly the same area as the 00 envelope. The integral and its evaluation giving θ* are in the [critical-cut calculation](Critical-cut-optimum-for-the-two-score-family.md). The 00-only arbitrary-convex-rank upper proof uses the identical dyadic argument in the a-coordinate. [Convex rank upper bound](Sharp-convex-rank-ceiling-for-zero-tags.md)

**PROVED ON PAPER.** The bound can also be approached on 11 alone. For a true 11 mixed row the old point is the reduction modulo one of (−A+a/2,−B+b/2). Zero or two wraps put its level outside the old range. A single wrap puts its level 1−L/2+m−n/2 below 7/6. As a lower old point has x>1/2, only the x wrap is possible, and B<b/2. Every odd return has e>2m, with an upper old partner at this critical cut. For tag 10 the x coordinate wraps and the upper-right y condition gives b_e<2B. For tag 01 the y coordinate wraps and the upper-left x condition gives a_e<2A. The wrapped coordinate in each case gives the other inequality, so both a_e<2A and b_e<2B hold. The rank J=(C−b)[n/(C−b)]ᵏ, with C=L+u, consequently obeys exactly the reflected mixed-return estimates for the positive finite 00 construction. Reflection preserves area. Using a positive β on the strict lower bound n>(1+β)h(C−b)/(C−b/2), and letting u,β,η,ε tend to zero after choosing a finite exponent in each example, proves the lower limit. The ordinary distance estimate on all-new rows is unchanged because endpoint tags agree on such rows. Each fixed rank gives grid height cap O(q²) at side q.

**COMPUTED.** The following replay checks the two physical rows, the limiting high 11 return, all four corner conditions, the odd-return inequalities for each modular carry and the large-trim area bound with exact rational arithmetic. It requires Python and z3-solver. [Symbolic checker](../work/phase15_complementary_tag.py)

    python work/phase15_complementary_tag.py
