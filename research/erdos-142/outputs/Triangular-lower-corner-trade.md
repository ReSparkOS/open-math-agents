# An oblique deletion in the lower old polygon

**LEAN-CHECKED.** At positive trim $10^{-9}$, moving the shoulder of the three-support tile by $u=(33/1024)(47963977/49970761)$ permits a window of 95 pairwise disjoint open trapezoids. Their total area lies in $(0.29685706614819,0.29685706614820)$. The area and containment theorems refer to the same set. [Rational window](CornerOptimalWindow.lean) · [Physical inclusion](CornerOptimalInner.lean) · [Admissibility](CornerOptimalTile.lean)

## Why a triangle suffices

**PROVED ON PAPER.** Write $s=p_1+p_2$, $A=25/42$, $B=23/21$, and let $\ell(n)=\min_i\{\beta_i+g_i(n-h)\}$ be the original left edge of the shoulder. Take $g=\min_i g_i=47963977/49970761$ and $u=gv$. Translate $\ell$ to $\ell-u$ and compute the odd-sheet guard and zero-sheet threshold from this shifted shoulder. In the lower old polygon retain
$$p_1-\tfrac12+g(s-A)>u.$$
Leave the two upper old polygons in place. In lower-old coordinates $X=p_1-1/2,\ t=s-A$, the discarded triangle has legs $u,v$ and unit coordinate Jacobian. Its area is $uv/2$ while $0\le u\le A-1/2$.

**PROVED ON PAPER.** For an old/old progression centered in a new sheet, both endpoint coordinates sum to the corresponding base coordinates without a carry. Indeed the two endpoint sums total less than $2c$, the middle base sum exceeds $2c-1$, and each coordinate carry is zero or one. Two upper endpoints exceed the maximum base sum. If both endpoints are in the lower or upper-right polygons, their first coordinates sum to more than one. The remaining case has a lower endpoint $p$ and an upper-left endpoint $z$. Put $s'=s(z)-B$, so the new base level is $n=h+t+s'>h$. The three upper-left walls imply
$$a<\min_i(\beta_i+g_i s')-X-\varepsilon
 \le \ell(n)-gt-X-\varepsilon <\ell(n)-u.$$
This excludes the proposed middle. Lean verifies this old-pair statement for arbitrary real displacement. [Physical row theorem](CornerOptimalGeometry.lean)

## Optimizing the displacement

**PROVED ON PAPER.** Fix all three shoulder slopes, the original upper walls and the uncapped perspective pole $C_0=771/1274$. The optimization below varies the single parameter $u$ at zero trim. Set $u_0=A-1/2=2/21$, $L=8/13$, $h=167/546$, $H=110/273$, $D=53/273$, and $K=19/182$. The strip height in the $(a,n)$ coordinates is
$$R_u(a)=\min\{L-a,H,\max(h,\max_i(h+(a+u-\beta_i)/g_i))\}.$$
For $0\le u\le u_0$, write $W(u)=\int_0^{1/2}R_u(a)\,da$. At each $n\in(h,H)$ the strip expands by the interval from $\ell(n)-u$ to $\ell(n)$. The rational inequalities $u_0<\ell(h)$ and $\ell(H)<\min(1/4,L-H)$ keep those edges inside the strip. Thus $W(u)=W(0)+u(H-h)$.

**PROVED ON PAPER.** The integral of the zero-sheet floor is
$$I(u)=\int_0^{1/2}R_u(a/2)w(a)\,da,\qquad w(a)=\frac{C_0-a}{C_0-a/2}.$$
The ratio $R_u(a)/(C_0-a)$ is nondecreasing on each affine segment and continuous across segments. Hence the floor lies below the roof. It also lies above $K$, where the odd-sheet guard ceases to restrict it. The script checks the initial inequality $K<R_0(a/2)w(a)$ by exact real arithmetic. Increasing $u$ preserves it. Now
$$I(u)-I(0)=\int_h^H\int_{2(\ell(n)-u)}^{2\ell(n)}w(a)\,da\,dn.$$
Since $w$ is decreasing, the inner integral is convex in $u$. Let $G(u)$ be the area removed by the guard from one odd sheet. Its contribution is constant where $D+2n\le h$. On the remaining levels $n<K$, the horizontal length removed is
$$\left[\tfrac12-C_0+\frac{n(C_0-\ell(D+2n)+u)}{D+2n}\right]_+,$$
which is convex in $u$. Each lift has physical Jacobian $1/4$. With $P$ the original old area, the total area
$$F(u)=P-\frac{u^2}{2g}+\frac{3W(u)-I(u)-2G(u)}4$$
is strictly concave on $[0,u_0]$.

**PROVED ON PAPER.** From $u_0$ to $1/5$, the side $p_2=0$ clips the discarded triangle. Its exact area becomes $u^2/(2g)-(u-u_0)^2/(2(1+g))$. Its derivative is at least $u_0/g>3(H-h)/4$. At each upper level the three lifted strips can collectively gain at most $3/4$ times the displacement, and the zero floor and odd guards only tighten. The total area decreases throughout this interval. Above $1/5$ we have $\ell(H)<1/5$, so the strip cannot expand further. These arguments cover every $v\ge 0$.

**COMPUTED.** Exact integration of the affine pieces, using rational upper and lower bounds for their logarithms, encloses the unique maximizer in $0.0321907187\le v\le0.0321911069$. Its limiting area lies in $[0.29686563040115,0.29686563040131]$. At $v=33/1024$ and trim $10^{-9}$ the full footprint has area in $[0.29686562878236,0.29686562883274]$. The finite 95-trapezoid witness uses a slightly smaller area. The symbolic checker excludes every one of the 211 physical and score failures, allowing the solver to choose any $u\in[0,1/5]$. [Optimizer and physical-row checker](../work/phase26_triangle_trade.py) · [Transcript](../work/phase26_triangle_trade.log) · [Trapezoid generator](../work/phase26_triangle_witness.py) · [Containment generator](../work/phase26_triangle_inclusion.py)

From the research/erdos-142 directory, with Python 3 and the z3-solver package installed, run

    python work/phase26_triangle_trade.py --rows --uniform-rows
    python work/phase26_triangle_witness.py
    python work/phase26_triangle_inclusion.py

**LEAN-CHECKED.** For all sufficiently large N, a subset of [1,N] avoiding every nonconstant three-term arithmetic progression has at least N·2^(−2.647383343√log₂N) elements. The explicit constant follows from the 95-trapezoid window above. A clean rebuild compiled 38 project modules and an ordinary interval audit, with 105 standard-axiom reports. At v=1/64 a smaller 94-trapezoid window gives the intermediate coefficient 2.6479293, with a separate clean rebuild of 42 modules and 116 reports. [Integer theorem](CornerOptimalHeadline.lean) · [Explicit sets in both interval conventions](../work/CornerOptimal_integer_scope.lean) · [38-module build](../work/phase26_optimal_clean.log) · [Intermediate theorem](CornerTriangleHeadline.lean) · [42-module build](../work/phase26_triangle_clean.log)

To rebuild either result from an empty directory, use the pinned environment described in [the rectangle build](Lower-corner-trade.md) and replace its Python command with the following, choosing CornerOptimal or CornerTriangle as the final argument.

    python3 work/phase26_corner_clean.py "$PWD/outputs" "$out" "$lean" "$deps" CornerOptimal
