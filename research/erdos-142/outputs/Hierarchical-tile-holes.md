# Sumset holes for a second height layer

**PROVED ON PAPER + COMPUTED.** At every cut \(5/4\le c\le31/24\), including both endpoints, the fully optimized limiting footprint has a conull torus sumset. A second layer with all existing points kept below it has no positive-area base on which to start. At the finite trims \(\epsilon=10^{-6},\eta=1/60000\), the exact hole for an arbitrary zero sheet depends on just one parameter, its furthest first base coordinate. The seven- and eight-polygon examples leave area \(92497/6000000000000\). A zero sheet extending arbitrarily close to \(a=1/3\) fills this residual as well.

**PROVED ON PAPER.** Reassigning the first construction's one-bit or zero-tag points to higher levels while preserving its entire old set below them cannot yield a nonvanishing additional area as the trims vanish. The reason is that torsion and ordinary midpoints of the full one-bit sheet force *one common convex function on the whole base*, across all later assigned levels. Reassigning some of the three original EHPS polygons instead changes this hypothesis. A bound below quantifies how much original area must be reassigned to open holes outside the original base strip. These statements concern a fixed footprint with specified separation; unrestricted redesign remains open.

## The finite hole exactly

**PROVED ON PAPER + COMPUTED.** Write \(L=3-2c,\ h=L-1/6,\ n=L-a-b\). The one-bit sheets occupy both tags over \(\eta<n<h,\ a,b>0\); the physical coordinates on a tag \(ij\) are \(((1-a+i)/2,(1-b+j)/2)\). Let \(P(c)\) be the three trimmed old polygons at cut \(c\). All sums below are torus sums. Write \(s=w_x+w_y\) using ordinary representatives \(0<w_x,w_y<1\). Equalities of measurable regions are up to sets of area zero. This convention does not claim that every individual boundary point is a sum.

Across this entire plateau the five fixed polygons have precisely the same uncovered region,
\[
                  11/6<s<11/6+\epsilon.
\]
For an exact finite certificate, sandwich their union between a common subset and superset. The common subset consists of \(P(5/4)\) and both high opposite-quadrant pieces at physical levels \(31/24+\eta/2<x+y<17/12\). The common superset consists of the low polygon and both full opposite-quadrant pieces at \(7/6+\epsilon<x+y<17/12\), even dropping the upper-left slant condition. For each of these two finite unions, the referee constructs its polygonal Minkowski sums, wraps each in both coordinates, and subtracts them from the unit square. Every remaining polygon lies inside the displayed strip and their areas sum to its exact area, \(\epsilon/6-\epsilon^2/2\).

In the zero-trim limit a shorter proof is available. The sum of \(P(5/4)\) with itself misses just \(3/2<s<11/6\). Every point in that hole is twice its tag-10 lift. Moreover at maximal \(h\) the two one-bit sheets replace precisely the original high quadrants from level \(c\) through \(17/12\), so their union with the old set is the same limiting EHPS footprint at every plateau cut. [Earlier exact hole calculation](High-sum-deletion-barrier.md)

Suppose now that any zero-tag footprint \(E\) is present, with \(A=\sup_{q\in E}a_q\), taking \(A=0\) if \(E\) is empty. On the remaining strip, the sum of two zero points has ordinary level less than \(11/6\). A zero plus one-bit sum has ordinary level between \(2\) and \(7/3\), incompatible with \(s\) after any integer carry. A zero and an old point can contribute only without wrapping. For an arbitrary \(q\in E\), the required old point \(p=w-q\) is in the open unit square and has level
\[
 p_x+p_y=s-(c-1/2+n_q/2)\in(2/3,7/6).
\]
Consequently its only remaining condition is \(p_x>1/2\), equivalent to \(a_q>2(1-w_x)\). Thus the residual strip has the additional restriction \(w_x\le1-A/2\). Its exact area is
\[
 Mz-\tfrac12z^2,\qquad M=(1/6-A/2)_+,\qquad z=\min(\epsilon,M).
\]
The area follows by integrating \(M-(s-11/6)\) over the surviving levels. In particular it is zero when \(A\ge1/3\). The sharp curved sheet on the plateau approaches \(a=1/3\), although a given finite approximation can stop earlier. [Sharp zero-tag region](Sharp-convex-rank-ceiling-for-zero-tags.md)

## What happens when existing fibres are moved above the others

**PROVED ON PAPER.** Suppose every original point of \(P(c)\) stays below every retained or newly added lifted point. This permits arbitrary subsequent reassignments, ordering and height formulas for the already occupied one-bit and zero points. Assume both one-bit sheets remain present on the full strip and at least one zero tag remains. Any height with the required squared-chord gain equates the heights of all occupied tags above a common base: use the repeated-endpoint rows in both directions. Call this height \(F(a,n)\). Ordinary midpoint rows in the tag-10 sheet make it midpoint convex. Boundedness on the open convex base implies convexity. The function \(R=F-\sup_{P(c)}H\) is nonnegative and obeys
\[
               R(q)\ \ge\ 2R(r)+\|p-q\|^2
\]
for every actual row with old endpoint \(p\), new endpoint \(q\), and new middle \(r\). This is a constraint on the *final height* even when successive stages use different offsets or scores. For every zero-tag endpoint the old-lower return towards the top of the strip ensures \(R(q)>0\), since the old and new endpoint representatives differ. The geometric ceiling for possible zero tags therefore still applies. On strips with \(\eta\ge\ell=h/2-(c-7/6)\), the same proof charges the possible small-bottom exception to the removed odd-sheet area. [Upper bounds with near-boundary exceptions](Sharp-convex-rank-ceiling-for-zero-tags.md)

Nor can the other even tag, 11, provide a gain inside the strip. The baseline fourth-lift obstruction extends to the whole plateau. For clarity, \(d=L-h=1/6\) is independent of the cut. A bounded convex nonnegative \(R\) has positive supremum (use a local row with distinct endpoints), approached near some corner via contractions of the closed base trapezoid about an interior point. Both bottom corners have incoming odd rows: for a nearby middle \((A,B,m)\) decrease the larger of \(A,B\) by \(2m\) to form a tag-10 endpoint \((a,b,3m)\). The old partner is upper-right, at level \(c-m/2\); the construction works in a neighborhood of the fixed tiny \(\eta\). Every existing 00 endpoint supplies an incoming old-lower row throughout a neighborhood of the upper \(a=0\) corner. A fixed 11 endpoint with \(a<1/3\) likewise supplies rows at the upper \(b=0\) corner: its old partner tends to \((1-d+a/2,b/2)\), strictly in the lower polygon. A corner approached by \(R\)'s positive supremum cannot admit these incoming rows, since the endpoint rank would be at least twice the middle rank.

For an 11 endpoint with \(a\ge1/3\) there is a direct cycle. Here \(2n<h\) and \(L-2n-a/2>0\), by \(L\le1/2\) and \(a+b+n=L\). Choose a sufficiently small \(v>0\) with \(m=2n+v<h\), then small \(0<B<b/2\) such that \(A=L-m-B>a/2\). The tag-10 lift at \((A,B,m)\) and the proposed 11 lift have old partners
\[
  p=(1-A+a/2,-B+b/2),\qquad
  p'=(1-a+A/2,1/2-b+B/2)
\]
in the two opposite returns. The first is old-lower, with level \(c-1/2+3n/2+v\); the second is upper-right, with level \(c-v/2\). Their coordinate conditions follow from \(A>a/2,\ A<2a,\ B<b/2\). The original tag-10 point at the same base as the 11 endpoint shares its height. The two returns contradict a nonnegative separated rank. [Detailed baseline corner and cycle argument](../work/phase10_fourth_barrier.md)

Finally the old set \(P(c)\) alone has no sumset holes outside \(2c-1<s<11/6+\epsilon\). Exact polygon subtraction shows this for the lower end \(c=5/4\). Between levels \(3/2\) and \(2c-1\) a tag-10 representative \(((w_x+1)/2,w_y/2)\) is an old upper-right point and doubles to \(w\). Conversely above \(2c-1\) a wrapped sum would exceed \(2c\), while an unwrapped sum in the unit square needs at least one upper-left endpoint, so its level must exceed \(11/6+\epsilon\). Extra higher-tier points outside the first strip can therefore project only to \(0<n<\eta\) or \(h<n<h+\epsilon\). Even granting all four physical lifts, their total possible area is at most
\[
         L\eta-\eta^2/2+\epsilon/6-\epsilon^2/2.
\]
The displayed finite constant uses the specified trims. The four lifts together have the area of the doubled base. For arbitrarily vanishing trims the corresponding outside area tends to zero without a parametric polygon computation: as the old trim tends down to zero the open sumsets at cut \(5/4\) exhaust the untrimmed open sumset, by taking strictly interior representatives in the old polygons. Thus the uncovered part outside \(3/2<s<11/6\) tends to zero in measure. Between \(3/2\) and \(2c-1\) the same right-hand old doubling argument applies uniformly across the plateau. The two omitted end strips also tend to zero. Combined with the charged convex upper bound inside the strip, this rules out a nonvanishing limiting gain from reassigning first-layer lifts above one another while leaving the original three polygons below them. It gives no impossibility claim for arbitrary interleaving with points of \(P(c)\).

## Quantitative cost of reassigning original points

**PROVED ON PAPER + COMPUTED.** Removing area \(\tau\) from the low tier, even if those sites are retained at higher ranks, can open at most \(\epsilon/6-\epsilon^2/2+150\sqrt{\tau}\) of total hole area if the tier initially contains the five common cells. If only original EHPS points are under consideration, reassigning area \(\tau_0\) of \(P(c)\) opens at most \(94\sqrt{\tau_0}\) *outside* its original sumset hole. The latter requires no condition on other layers. For instance, exposing outside area \(h_0\) in this manner requires \(\tau_0\ge(h_0/94)^2\). These are bounds on area changing tiers; such reassignments need not delete sites from the final tile.

For a convex cell \(S_i\) choose a square \(c_i+[-r_i,r_i]^2\subset\overline{S_i}\). A point in \(S_i+S_j\) contracted about \(c_i+c_j\) by factor \(1-\lambda\) has a square of possible first endpoints of area \(4\lambda^2\min(r_i,r_j)^2\). To see this, write the point as \((1-\lambda)(u+v)+\lambda(c_i+c_j)\) and vary the first endpoint by a vector of supremum norm less than \(\lambda\min(r_i,r_j)\), varying the second by its negative. Removing area \(\tau\) eliminates at most \(2\tau\) of the representations. Choose \(\lambda\) just above \(\sqrt{\tau/2}/\min(r_i,r_j)\) whenever this is below one. The lost shell has area at most \(2\lambda|S_i+S_j|\). If this choice exceeds one, the entire polygon area already satisfies that bound. Projection to the torus cannot increase shell area. Sum over unordered pairs, then let the strict slack tend to zero.

The referee inscribes each square at the rational vertex barycentre and computes the support-line distances exactly. For the five common cells the sum of \(|S_i+S_j|/\min(r_i,r_j)\) is \(5408681427160867/51132340950000\), less than \(150/\sqrt2\). For \(P(c)\) use the fixed squares at the smallest cut and the Minkowski areas at the largest cut; the corresponding sum is \(2252828500009/34090500000<94/\sqrt2\). The proof counts lost representations after arbitrary measurable reassignments. [Exact referee](../work/phase15_hierarchy_scout.py)

    python work/phase15_hierarchy_scout.py
