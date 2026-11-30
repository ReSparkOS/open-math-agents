# A score-independent upper bound for every cut and strip

**PROVED ON PAPER.** Let \(P_c\) be the three old EHPS polygons cut at sum \(c\), with gap \(\epsilon\ge0\). Both one-bit sheets are filled on the entire doubled strip
\[
2c-1+\eta<w_x+w_y<2c-1+h,\qquad w\in(0,1)^2 .
\]
Allow an arbitrary measurable zero-tag region in the same strip, with \(0\le\eta<h\), \(c\le17/12\). Every tile admitting a squared-chord height has area at most \(85/288=0.295138888\ldots\) if the strip ends at or below \(11/6\). When the construction assigns every new point greater height than every old point, the same bound holds for unrestricted strip endpoints and all \(\epsilon\ge0\). [Circle theorem](CircleHeightOptimum.lean) · [Definition of the starting family](Refined-three-lift-lower-bound.md)

The following function gives a stronger bound at each cut. On \(7/6\le c\le17/12\), it is the exact upper bound from horizontal slice capacities when the strip is expanded to the largest allowed support and the old gap is removed:

\[
H(c)=\begin{cases}
85/288-u/4-u^2/2,&7/6\le c\le5/4,\quad u=5/4-c,\\
85/288,&5/4\le c\le4/3,\\
7/24+w/12-w^2/2,&4/3\le c\le17/12,\quad w=17/12-c .
\end{cases}
\]

The middle formula limits what these horizontal inequalities alone establish. Equality would require simultaneously compatible sections along other directions and a global height.

## Forced lower strip edge

**PROVED ON PAPER.** Write \(a=1-w_x,b=1-w_y\), \(L=3-2c\). If the band of allowed \(a+b\) meets \((1/2,3/2)\), choose positive \(s,t<1/2\) with \(s+t+1/2\) in that band. Put \(U=(s+1/2,t)\), \(V=(s,t+1/2)\) in \((a,b)\) coordinates. The sum of the two distinct physical one-bit lifts of \(U\), modulo one, is the doubled point underlying \(V\); and conversely. Thus both lifts at \(V\) are middles for the same pair of lifts at \(U\), and both lifts at \(U\) are middles for the pair at \(V\). Adding the four strict inequalities gives a contradiction. The connected strip therefore lies entirely in \(a+b\le1/2\) or in \(a+b\ge3/2\); either triangle has area \(1/8\). For \(c\ge7/6\), \(a+b<L\le2/3\), so only the first alternative is possible. The lower edge of the one-bit physical sum is then at least \(5/4\) and that of the zero sheet at least \(3/4\).

## Horizontal slice calculation

**PROVED ON PAPER.** At any height \(y\), the planar footprint restricted to the horizontal circle inherits a strict admissible height. Its occupied length is at most \(1/2\). For the maximal strip and \(c\ge5/4\) the five baseline pieces at \(\epsilon=0\) agree up to boundaries with the full EHPS set \(T_0\), of area \(7/24\). Indeed the two one-bit sheets restore all points of the opposite-tag quadrants with \(c<x+y<17/12\). In the upper-left quadrant \(x+y>5/4\) implies \(2x+y>3/2\), since \(x>x+y-1\). An untrimmed baseline at smaller \(c\) is contained in this same \(T_0\). Decreasing \(h\), increasing \(\eta\), or opening \(\epsilon\) only removes points from the relaxed host.

All zero-tag coordinates satisfy \(1/4<x,y<1/2\). For \(1/4<y<1/2\), the horizontal section of \(T_0\) is
\[
1/2<x<\min(1,17/12-y).
\]
There is no available length up to \(y=5/12\). Above that level let \(g=y-5/12\); the available length is exactly \(g\). Deleting any baseline mass on a saturated row only releases that same amount for additions. For the maximal strip at \(c\ge5/4\), the support width of the optional zero sheet on this upper band is \(w=17/12-c\). Its two endpoints have sums \(c-1/2\) and \(11/12\). The maximum net gain permitted by these rows is therefore
\[
\int_0^{1/12}\min(g,w)\,dg .
\]
This gives the middle and upper cases of \(H(c)\), and the universal ceiling \(7/24+1/288\).

For \(7/6\le c<5/4\) the forced trim keeps the physical new sheets unchanged in the maximal-strip relaxation. The old polygons lose the cap \(c<x+y<5/4\). In the upper-left quadrant its width at fixed sum \(s\) is \(s-1\), so its loss is \(u/4-u^2/2\). In the lower-right quadrant with \(y<1/4\), where zeros cannot occur, the removed width at fixed \(s\) is \(5/4-s\); the loss is \(u^2/2\). Finally put \(y=1/4+v\). For \(0<v<u\), the zero support at this height has width \(v\) whereas the lost old right interval has width \(u\). This removes a further \(\int_0^u(u-v)\,dv=u^2/2\) from the horizontal relaxation. Elsewhere on \(1/4<y\le5/12\), the zero width is at least \(u\). Above \(5/12\) it is \(1/6\), enough for the missing \(u\) and the pre-existing slack \(g\le1/12\). This proves the lower case.

## Allowing the top of the strip to vary

**PROVED ON PAPER.** The specified bands below \(11/6\) require no order assumption on the planar height. For the broader family of old/new separated heights and \(c>7/6+\epsilon\), the full strip cannot reach any ordinary doubled sum \(s\in(11/6+\epsilon,2)\). Such an \(s\) can exist only for \(\epsilon<1/6\). Choose an old upper-left point with first coordinate \(3/8\) and ordinary sum \(7/6+\epsilon+t\). Choose its partner so that their ordinary vector sum is \((s/2,s/2)\). Its first coordinate is \(s/2-3/8>1/2\) and its sum is \(s-7/6-\epsilon-t\in(2/3,7/6)\) for sufficiently small \(t>0\). The coordinates and old cut inequalities all hold, and the endpoints are distinct. Each one-bit lift of \((s/2,s/2)\) would be a middle of this old pair, which is impossible if its height exceeds both old heights. The allowance from enlarging the doubled band up to \(11/6+\epsilon\) costs at most \(3/4\) of its base area, hence at most \((3/4)\epsilon(2-11/6)=\epsilon/8\).

The old gap itself pays the entire allowance. The upper-left section of \(T_0\) at fixed sum \(s\) has width \(w(s)=\min(s-1,3/2-s)\) for \(7/6\le s\le17/12\). Its portion with \(7/6<s<7/6+\epsilon\) is missing from the candidate, was present in the maximal-strip bound \(H(c)\), and lies on rows above \(y=1/2\) with no optional zero sheet. Every one-bit point has physical sum greater than \(c\), so it cannot fill this gap. The width function is concave, with \(w(7/6)=1/6\) and \(w(s)\ge1/12\) throughout. Integrating its secant on the missing interval gives a lost area at least \(\epsilon(1/6+1/12)/2=\epsilon/8\). Thus \(H(c)\) applies to the active-old family even after freely varying the top of the strip.

If \(c\le7/6+\epsilon\) the upper old polygons are empty. The old lower polygon contributes at most \(7/36\), and either of the two possible base triangles has area \(1/8\); all three sheets together give at most \(3/32\). The resulting bound \(83/288\) is already below \(7/24\), including every \(c<7/6\).

**COMPUTED.** For any rational \(c,\eta,h\) satisfying the strip bound and forced trim, the checker computes the area of the support after capping each horizontal section at \(1/2\). It uses all six polygonal supports, with the zero sheet fully available and the old gap set to zero. It clips polygons with rational inequalities, partitions at the ordinates of their vertices, and integrates the capped affine widths exactly. At cuts \(7/6,6/5,5/4,31/24,4/3,11/8,7/5\), the respective maximal-strip bounds are \(13/48,1013/3600,85/288,85/288,85/288,113/384,703/2400\). Run `python work/phase14_family_horizontal_cap.py`. [Exact checker](../work/phase14_family_horizontal_cap.py) · [Output](../work/phase14_family_horizontal_cap.log)
