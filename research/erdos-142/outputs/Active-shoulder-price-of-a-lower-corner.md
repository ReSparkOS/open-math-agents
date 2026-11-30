# The exact price of moving the upper shoulder

**PROVED ON PAPER.** Fix the two upper old polygons, both odd sheets of the new tile, and the requirement that two old endpoints have no new midpoint. For a prescribed shoulder the lower old sites that must be deleted can be identified individually. This gives a necessary and sufficient deletion and its area for this row-exclusion test. It permits arbitrary measurable choices in the lower polygon. An alternative height that permits old–old rows would require a different test.

Use the three-support parameters $A=25/42$, $B=23/21$, $c=31/26$, $L=8/13$, $h=167/546$, $H=110/273$, with $h=A+B-(2-L)$ and $H=h+c-B$. Write $t=s-A$ and $x=p_1-1/2$ for a lower old site $p$. Its domain is $0<t<B-A$ and $0<x<x_{\max}(t)=\min(1/2,A+t-1/2)$. These coordinates have unit area Jacobian.

The unchanged shoulder is the concave, increasing minimum $\ell(n)=\min_i(\beta_i+g_i(n-h))$ of the three old affine supports. Its interpretation in the upper-left polygon is the identity $\ell(n)=B+n-h-1+\tau(B+n-h)$. In a high new section at level $n$, let the occupied first-coordinate deficiency $a=1-w_1$ run through $(l(n),\min(1/2,L-n))$, where $l(n)\ge0$. Empty sections are omitted. In the present family $n>h$ implies that the lower-return guard is already satisfied, so these full open intervals occur in both odd sheets. Open boundary values have no effect on the area.

For each $t$ take
$$
 X(t)=\left[\sup_{h+t+\varepsilon<n<H}\{\ell(n-t)-\varepsilon-l(n)\}\right]_+ ,
$$
over occupied sections, interpreting an empty supremum as giving $X(t)=0$. The least possible area of lower-old deletions is exactly $\int_0^{B-A}\min(x_{\max}(t),X(t))\,dt$.

To see necessity, an upper-left partner must have level $s'=B+n-h-t$ in $(B+\varepsilon,c)$. Its first coordinate ranges from $3/2+\varepsilon-\tau(s')-s'$ to $1/2$. Both endpoints lie inside the additional unit-square restrictions on this level interval, as checked by the original polygon inequalities. As the partner varies, $a$ ranges over $(-x,\ell(n-t)-\varepsilon-x)$. This interval intersects the occupied new section precisely when $x<\ell(n-t)-\varepsilon-l(n)$. The resulting coordinate sum is the required doubled base; any occupied lift is a physical modular midpoint. Such a lower site must be deleted. Conversely, a double-coordinate carry is impossible: subtracting even one unit from the total of the two old levels gives less than $2c-1=2-L$, whereas every new base has sum greater than $2-L$. With no carries, two old points on the right cannot have first-coordinate sum below one, and two upper points have level sum greater than two. The only remaining pair is lower-old with upper-left. It has $n>h+t+\varepsilon$, so no lower new section creates an additional obstruction.

## Uniform movement and its derivative

Take $l(n)=\ell(n)-\delta$ with $0<\delta<\min(\ell(h),A-1/2)$. All shifted high sections have nonempty span, including at $H$ from below, since $\ell(H)<L-H<1/2$. For $0<t<H-h-\varepsilon$ concavity makes the supremum occur in the limit $n\uparrow H$. Thus
$$
 X(t)=\big[\delta-\varepsilon-(\ell(H)-\ell(H-t))\big]_+ .
$$
Here $X(t)<x_{\max}(t)$ and the price derivative with respect to $\delta$ equals the length of the set of $t$ where $X(t)>0$. This accounts for actual support slopes, including transitions within the deletion. At $\delta=(\min g_i)/64$, only the last support contributes, and the simple triangle is sharp at zero trim. At $\delta=(33/1024)\min g_i$, two supports contribute.

The derivative of the whole limiting area also includes the new guard and zero sheet. Write $R_\delta(a)$ for the permitted roof, $C=771/1274$, $D=53/273$, and let $G$ be the area removed by the lower guard in one odd base sheet. With $W(a)=(C-a)/(C-a/2)$ one obtains
$$
 \Theta'(\delta)=\tfrac14\left(3\int_0^{1/2}\partial_\delta R_\delta(a)\,da-
 \int_0^{1/2}W(a)\partial_\delta R_\delta(a/2)\,da-2G'(\delta)\right)
 -{\rm measure}\{t:X(t)>0\}.
$$
On each positive-slope roof interval its derivative is that same slope, since the inverse shoulder is evaluated at $a+\delta$. It vanishes on the constant and physical-cap intervals. For $h<z=D+2n<H$ the guard threshold is $a_*(n)=C-n(C-\ell(z)+\delta)/z$. Over this range the physical cap is $1/2$. Thus $G'$ integrates $n/z$ only where $a_*<1/2$. Other levels do not vary with the displacement. Boundaries of the relevant intervals have length zero, which justifies differentiating the finite piecewise-smooth integrals.

**COMPUTED.** The rational enclosure for the two-piece optimal old cut at $v=33/1024$, $\delta=v\min g_i$, is $[0.296865935894,0.296865935895]$ in the limit and $[0.296865935017,0.296865935068]$ for trim $10^{-9}$. The latter passes all 211 physical and score counterexample queries. The limiting savings over the simple one-slope triangle are greater than $0.00000030620$. The total-area derivative is positive at $v=4332853/134217728$ and negative at $2166427/67108864$, so there is an interior maximum on that short closed interval. This sign check does not establish global optimality. The slightly larger cut restoring these points is separate from the simple $33/1024$ triangle used for the Lean theorem. [Price and integration](../work/phase25_active_corner.py) · [Physical row check](../work/phase25_active_corner_referee.py) · [Exact output](../work/phase25_active_corner_referee.log) · [Derivative brackets](../work/phase25_active_corner_derivative.py) · [Derivative output](../work/phase25_active_corner_derivative.log)
