# Arbitrary masks on the upper corner reduce to two support values

**PROVED ON PAPER.** Start from the finite three-sheet joint corner construction, with \(L=153/265\), notch depth \(b=1/365\), crop width \(D=9/848\), old trim \(e=10^{-12}\), and top trim \(\eta=10^{-8}\). Consider the following class of measurable redesigns.

- Keep an arbitrary measurable mask on each of its three upper sheets. The masks may differ on every sheet.
- Restore arbitrary measurable subsets of the full analytic old 00 vertical crop and old 01 slant notch. Any part of the retained old tile may also be deleted.
- Keep the property that two retained old endpoints never have a retained upper midpoint. In particular this property is necessary if all old heights are strictly below all upper heights and satisfy weak midpoint convexity.

The area of every redesign in this class exceeds the **actual starting witness area** by at most \(1.5\cdot10^{-13}\). This is a comparison with the full measurable area of the starting witness, whose published lower bound is \(0.2971430496001119\). The comparison leaves open changes to the tier ordering, upper patches outside the original upper corner, and insertions elsewhere in the old tile.

## The two support values

Write \(X=L/2,\ A=1/2+X\). For each upper base \(w\), put
\[
 s=w_x-A,\qquad v=w_x+w_y-1-A,\qquad r=s+v.
\]
Set \(R_0=1/4-L/2+35/702+e/2,\ R=R_0+b\). The top base is the polygon \(\eta<v<s<D,\ r<R\), up to boundary and its vertical subdivision seam. Let \(U\) be the union of the three retained masks in base coordinates. Suppose \(|U|>0\) and put \(d=\operatorname{ess\,sup}_U s,\ r_*=\operatorname{ess\,sup}_U r\). Then \(\eta<d\le D,\ d+\eta\le r_*\le2d,\ r_*\le R\). Almost every retained base belongs to the same polygon with cuts \(d,r_*\). Each of the three physical lifts scales area by \(1/4\). Consequently their total area is at most
\[
 W(d,r_*)=\frac38(d-\eta)^2-\frac34(d-r_*/2)_+^2.
\]
The starting mask attains \(W(D,R)\).

Write \(t(p)=2p_x+p_y\) and \(t_* =11328900000003869/7738000000000000\). For ANY base \(w\) in the open starting top polygon the following statements hold.

- At a restored old 00 point \(p\), if \(p_x-X<s(w)\), then \(q=w-p\) lies in the first retained old trapezoid and \(q_y>12/25\).
- At a restored old 01 point \(p\), if \(R+t(p)-t_*<r(w)\), then \(q=w-p\) lies in that same trapezoid and \(q_y<1/20\).

**LEAN-CHECKED.** These are uniform implications, before choosing any masks or taking suprema. The file also checks \(p,q\) form a modular row about each of the three half-lifts of \(w\). For the first implication, the old score gives \(p_x+p_y>73/100\) uniformly: its roof is at least \(1/5\) and \(C-a\ge(23/100)(C-a/2)\). [Uniform partner certificate](JointCornerSupportPrice.lean)

**PROVED ON PAPER.** Choose a sequence of genuinely retained upper bases with \(s\) approaching \(d\), and a possibly different sequence with \(r\) approaching \(r_*\). For each individual restored 00 point with \(p_x-X<d\), the corresponding first-sequence partners must eventually be deleted from the original old trapezoid. The same assertion holds along the second sequence for each restored 01 point with \(R+t(p)-t_*<r_*\). For a common base \(w\) reflection \(p\mapsto w-p\) preserves physical area. The two sets of partner images are disjoint by their \(y\)-coordinates, even though they use different bases. For each index their areas sum to at most the total old deletion. Bounded convergence then charges the total area of both indicated restored subsets to the deletion. Level lines at the support values have zero planar area. The argument only needs retained masks of positive area when constructing the sequences. Null masks can be discarded when upper-bounding area.

Thus the genuinely free restorations are bounded by the vertical layer with \(X+d\le p_x<X+D\), and the part of the diagonal notch with \(t_*-R+r_*\le t(p)<t_*\). Put \(\beta=\max(0,r_*-R_0)\). The latter area equals \((b^2-\beta^2)/2\): in coordinates \(p_x=1/4+i,\ p_x+p_y=(3-L+e)/2+j\), the starting notch has \(i,j>0,\ i+j<b\), and the remaining smaller notch has \(i+j<\beta\). The affine coordinate change has absolute determinant one. The full notch is in the old strip, as follows from \(0<b=1/365\), \(a=1/2-2i\), \(n=e+2j<h=3L-3/2\), and the unit-coordinate inequalities there. This also suffices as an upper bound if a smaller old donor is used.

## The scalar price of the vertical layer

Let \(H=(3L-1)/2\) and \(T=L-1/2\). For \(0\le z\le D\), the full allowable old zero cross-section at \(p_x=X+z\) has physical width
\[
 f(z)=T+z-\frac{(1+e)H(T+z-e/2)}{H+z-e}.
\]
Indeed \(a=1-L-2z\). The top of the old zero section is \(p_y=1/2\) since the roof at \(a\) equals \(L-a\), while the roof at \(a/2\) equals \(H\). The score floor exceeds \(e\); the width formula follows by subtracting that floor from the top in \(n\) and dividing by two. The required branch comparisons hold at both rational endpoints and are affine in \(z\). Put \(J(d)=\int_0^d f(z)\,dz\). For \(J(D)-J(d)\) this counts the entire candidate donor area, independently of any numerical lower rounding in the finite witness. We have \(0<f(0)<e\) and \(0<f'(z)<1/3\), since
\[
 f'(z)=1-\frac{(1+e)H(H-T-e/2)}{(H+z-e)^2}
\]
is increasing and its endpoint bounds are rational.

Consequently the gain over the starting witness is at most
\[
 G(d,\beta)-G(D,b),\qquad
 G(d,\beta)=W(d,R_0+\beta)-\beta^2/2-J(d).
\]
If \(r_*<R_0\) we enlarged the upper polygon for this bound. All constants in the comparisons that follow are checked by the [rational replay](../work/phase36_joint_support_price.py).

## Uniform numerical ceiling

On the convex part \(d\ge(R_0+\beta)/2\) of the scalar region, the negative Hessian of \(G\) is
\[
 \begin{pmatrix}3/4+f'(d)&-3/4\\-3/4&11/8\end{pmatrix}\ \succeq\ I/5.
\]
At the starting values, direct rational substitution gives partial derivatives
\[
 g_d=\frac{-29165603357178463511604053}{120486463499680111080000000000000},
 \qquad g_\beta=\frac{6649998641981}{7242768000000000000}>0.
\]
Because \(\beta\le b\), the notch derivative gives a nonpositive first-order term. Completing the square in the remaining width variation bounds the gain by
\[
 \tfrac52 g_d^2<1.5\cdot10^{-13}.
\]

If \(d<(R_0+\beta)/2\), then \(r_*\le2d\) implies \(\beta=0,\ d<R_0/2\). On this interval \(G(d,0)\) is convex since \(3/4-f'(d)>0\). The endpoint at \(d=\eta\) has value \(-J(\eta)<0\), while \(d=R_0/2\) has positive value by \(J(d)\le f(0)d+d^2/6\). The maximum is therefore bounded by the already treated kink boundary.

Finally if the retained top has zero area, all old deletions can be ignored. In addition to \(J(D)+b^2/2\), restoring the zero sheet below \(X\) could recover at most \(e/4\): for \(1-L\le a\le1/2\) both roofs are \(L-a\) and \(L-a/2\), giving physical width at most \(e\,a/[4(C-a/2)]<e\) on an \(x\)-interval shorter than \(1/4\). The rational replay checks \(f(0)D+D^2/6+b^2/2+e/4<W(D,R)\), so removing the entire upper patch decreases area.
