# The cheapest way to open variable heights along a horizontal seam

**PROVED ON PAPER.** On the old bottom polygon of the checked joint tile, only pairs of points near the bottom can realize the long horizontal seam with zero vertical carry. Allow a different opening height at every horizontal position. For a target seam interval \(J=(a,b)\) let \(c=(a+b)/2\), \(w=b-a\); assume \(L<c<1\), \(w\le2(1-c)\). Consider deleted points of that polygon and any measurable upper base \(U\subset J\times(0,H)\) that no retained old pair can sum to, modulo one. Suppose the full old rectangle \((c,1)\times(0,H)\) is available before deletion, up to null sets. Then
\[
             |U|\ \le\ \frac{2w}{1-c}\,|\mathrm{deletion}|.
\]
Every half-lift scales base area by \(1/4\). For \(a=1/2\) and the horizontal seam endpoint \(b=A+R/2\), at most two lifts at each base can recover less than 84 percent of the deleted area. Three lifts can repay the cost. This differs from the fixed-height problem, where a horizontal cut is itself optimal. [Seam location](Three-seams-of-the-joint-tile.md)

**Proof.** Let \(f(x)\) be the deleted vertical length in \((0,H)\) at \(x\in(c,1)\). If \((X,Y)\in U\) and \(x+x'=1+X\), then \(f(x)+f(x')\ge Y\) wherever both old columns are full before deletion. Indeed the potential pair of vertical coordinates \(v,Y-v\) ranges over an interval of length \(Y\). If the two deletions cover less than that length, a retained pair gives the forbidden sum. Thus the fibre length of \(U\) at \(X\) is also at most \(f(x)+f(x')\).

One can average this inequality with both old abscissae uniform in \((c,1)\) and \(X\) uniform in \(J\). Pick vectors \(u,v\in\mathbb R^3\) of length \((1-c)/2\) whose sum has length \(w/2\). Take \(T\) uniform on the unit sphere in three dimensions. A projection of \(T\) onto any fixed unit vector is uniform on \([-1,1]\): the spherical area between two horizontal levels is proportional to their separation. Set
\[
 x=(1+c)/2+u\cdot T,\qquad x'=(1+c)/2+v\cdot T,\qquad X=x+x'-1.
\]
These three variables have the required uniform marginals. Taking expectations yields the bound. Null sets of deficient old columns do not affect this coupling.

**PROVED ON PAPER.** The constant is sharp in the local bottom-pair problem. Delete \(0<y<t(x-c)_+\). Its cost is \(t(1-c)^2/2\) when \(t\) is small enough. Any pair with abscissae summing to \(1+X\) now has vertical sum at least \(t(1+X-2c)\). Over \(J\) this wedge has area \(tw(1-c)\), attaining the bound. The other row types and height order must still be checked for the full torus construction. Cutting the wedge along \(2X+Y<2b\) removes at most a quantity of order \(t^2\) at the right end. For \(a=1/2,\ b=A+R/2\) and \(H\le1/25\) the required rectangle is indeed in the old polygon: \(x>L,\ x+y<1+H<L+1/2,\ 2x+y>2c>1/2+L+\delta\) and the remaining unit and upper-sum constraints hold. Internal vertical subdivisions remove null sets only.

**COMPUTED.** For the frozen conservative exchange \(a=1/2,b=79/100,c=129/200,t=1/25\), keeping two tags throughout the trimmed wedge and a third only for \(X>29/50\) gives physical added mass \(7656714628000051/2720000000000000000\). The removed triangle has area \(5041/2000000\). The Lean mass witness uses a slightly enlarged triangle to handle its boundary and certifies area at least \(0.2974375182133472\). [Independent geometry replay](../work/phase37_tilted_referee.py) · [Retained mass](TiltedSeamMass.lean)

