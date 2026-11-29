# A wider third lift from sharper return inequalities

**PROVED ON PAPER + COMPUTED.** The following six open polygons support a bounded measurable planar height satisfying the EHPS unit squared-distance inequality. Their total area is $11866853377853/40500000000000\approx0.2930087253790864$. With the EHPS transfer this gives leading constant $2\sqrt{\log_2(40500000000000/11866853377853)}\approx2.6615668079$. This result uses the same construction and transfer as the earlier six-piece example, with different parameters and a stronger estimate on the mixed midpoint rows. [Six-piece construction](../outputs/Three-lift-planar-lower-bound.md) · [Exact checker](phase9_joint_small_c.py)

Let $P$ be the three open EHPS polygons with $\varepsilon=10^{-6}$, retaining only ordinary coordinate sums below $5/4$. Use $C=9/16$, $L=1/2$, $N=1/3$, and $\eta=1/60000$. A new point is $(w+t)/2$ with $w\in(0,1)^2$ and a tag $t\in\{0,1\}^2$. Write $a=1-w_x$, $b=1-w_y$, $n=w_x+w_y-3/2$, so $a+b+n=L$. Keep tags $(1,0)$ and $(0,1)$ on $\eta<n<N$. Keep tag $(0,0)$ there when $a>1/100$ and $n>N-(7/25)a$. These three new pieces form $Q$. The old and new unions are disjoint. In fact their doubles are disjoint, since an old point paired with itself cannot have a new middle.

**PROVED ON PAPER.** Use $f(n,a)=n/(C-a)$ and the convex rank function $R(n,a)=(C-a)f(n,a)^{10000}$. For a mixed row with old endpoint $p$, new endpoint $q$ and new middle $r$, the necessary rank gain holds uniformly:

$$f(n_q,a_q)/f(n_r,a_r)>1+11/22500.$$

When $q$ has an odd tag, set $s=n_r$ and $d=n_q-2s$. The ordinary level of $p$ is $5/4-d/2$. Indeed it is congruent to this number modulo one, and its neighboring integer translates lie outside the permitted old levels. Write

$$D=n_q(C-a_r)-s(C-a_q).$$

If $p$ is in the low old polygon, $d>1/6$ and $s<1/12$. Using $a_r<L-s$ and $a_q>0$ gives

$$D>(2s+1/6)(C-L+s)-sC=2s^2-13s/48+1/96\ge23/18432.$$

The denominator $s(C-a_q)$ is at most $C/12$, so the relative gain exceeds $23/864$.

If $p$ is in an upper old polygon, $d>0$, $a_q<2a_r$ and $b_q<2b_r$. For tag $(1,0)$, the reflected coordinates before reduction are $-a_r+a_q/2$ and $1/2-b_r+b_q/2$. Unless the first wraps, their sum is less than one, excluding both upper polygons. Wrapping makes the first coordinate greater than $1/2$, so this upper polygon requires its second coordinate below $1/2$. This gives the two inequalities. For tag $(0,1)$ exchange coordinates; the upper polygon with wrapped second coordinate requires first coordinate below $1/2$. It follows from $b_q<2b_r$ that $2a_r-a_q<L+d$. Thus

$$D>s(C-L)+d(C-a_r-s)>s(C-L),$$

giving relative gain greater than $(C-L)/C=1/9$.

For tag $(0,0)$, the reflected coordinates are $1/2-a_r+a_q/2$ and $1/2-b_r+b_q/2$, both in $(0,1)$. Their sum is $1-L/2+n_r-n_q/2<7/6$. Only the low polygon is possible and it requires $a_q>2a_r$. With $m=7/25$,

$$\frac{f_q}{f_r} > \left(1-\frac mN a_q\right)\frac{C-a_q/2}{C-a_q}
=1+\frac{(1/2-Cm/N)a_q+(m/(2N))a_q^2}{C-a_q}
>1+11/22500.$$

The prefactor $(C-a_q)/(C-a_r)$ in $R_q/R_r$ exceeds $(C-L)/C=1/9$. The binomial terms of orders zero through six alone give $R_q/R_r>(1/9)\sum_{j=0}^6\binom{10000}{j}(11/22500)^j>5/2$. Also $R\ge (C-L)(\eta/C)^{10000}>0$ throughout the new pieces.

**PROVED ON PAPER.** For clarity, if $h_P$ is the old nonnegative height with upper bound $M$, put $B=2M+5$ and use $h_Q=B+KR+\lVert w\rVert^2/2$ on the new polygon union, with $K=5(B+5)/[(C-L)(\eta/C)^{10000}]$. Two old endpoints cannot have a new middle: wrapping would force their ordinary levels to sum above $5/2$, while without a wrap one endpoint must be in the upper left polygon and the other in the low or upper right polygon, requiring total level above $11/6$. On a mixed return to $Q$, use $R_q-2R_r\ge R_q/5$ to pay for $B$, the base quadratic and the ordinary squared cost. On a row with new endpoint and old middle the additive constant $B$ suffices. On an all-new row each doubled-base coordinate lies in $(1/2,1)$, so the modular base midpoint gives the ordinary midpoint, and both original endpoint tags coincide. The base quadratic then contributes precisely the ordinary squared endpoint distance. The perspective of the convex function $v\mapsto v^{10000}$ gives convexity of $R$ in $(n,a)$ and a nonnegative rank contribution on these rows. Thus all continuum rows are covered. Boundedness at fixed parameters gives planar cap exponent one in block order.

**COMPUTED.** `python work/phase9_joint_small_c.py` with `z3-solver` checks every piece intersection and all 1,134 unordered-endpoint chamber/carry branches. It proves 1,068 empty, with 19 old-only, 27 old-middle/new-endpoint, 9 new-only, 4 odd-return/low-old, 4 odd-return/high-old, and 3 $00$-return branches. For each surviving mixed return it checks the linear structural predicates and independently asks if the exact quadratic inequality $n_q(C-a_r)\le (22511/22500)n_r(C-a_q)$ can hold. All eleven are infeasible. Rational clipping gives the three new areas $266646667/9600000000$, $266646667/9600000000$, and $218183/162000000$. All six areas are checked separately from midpoint feasibility. [Referee](phase9_joint_small_c.py)

**COMPUTED.** The optional side-96 finite-section check anchors the grid at (164/375, 3767/8000), strictly inside the new 00 patch. Its 2,705 occupied sites include nine sites of that tag. Repeated removal of exposed equal-double classes empties the full planar section. Add --grid to replay the check. The JSON describes all six open polygons with integer half-planes, rational vertices, individual areas and frozen parameters. [Machine-readable footprint](phase9_joint_small_c.json)
