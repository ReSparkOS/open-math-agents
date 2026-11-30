# Finite unions of admissible outer-seam gates

**PROVED ON PAPER, pending independent review and a full Lean transfer.** The [two-score integer result](Buffered-outer-seam-integer-lower-bound.md) extends to a finite ordered family. With 128 extra scores the explicit area certificate below gives, for all sufficiently large $N$,
$$r_3(N)\ge N\,2^{-2.639743\sqrt{\log_2 N}}.$$
The end-to-end Lean-checked coefficient at this checkpoint is $2.639783862211$.

## Finite extension lemma

Keep the original outer base, its two full lifts, the entire original curved third lift and linear guard $Y>s-X$. Let $b=62995820000019/76000000000000$, $l=2b-1$, and $1<\rho\le1.0009$. Take any finite strictly increasing sequence of poles $0.17<p_j\le1/4$. For each pole set
$$d_j(X)=X-p_j,\qquad u_j=\max\left(0,\frac{b-p_j}{1/2-p_j}-\frac{2}{\rho}\right).$$
At pole $j$ one may add any measurable part of the base satisfying the linear guard and
$$Y>\rho(l-X)\frac{X-p_j}{(1+X)/2-p_j},\qquad Y>u_jd_j(X)+\epsilon,$$
where $\epsilon>0$ is fixed. Points are added only on the 01 sheet.

**Proof.** The row classification in [the two-score geometry](BufferedSeamGeometry.lean) uses only the linear guard of a 01 endpoint in establishing its conclusion about the midpoint coordinates. The same argument applies to the union. No old-old pair has an outer midpoint and all-outer rows give ordinary midpoint identities on the doubled base, with the same squared-chord relation. An old endpoint in a mixed row forces either $2Y_m\le Y_z$, or $X_m\ge(1+X_z)/2$ and $Y_m\le l-X_z$ with a gated 01 endpoint.

At pole $j$ form $J_j=d_j[Y/d_j-u_j]_+^K$ for a common positive integer $K$ such that $\rho^K\ge 8$. On the base, $1/4\le d_j<1$ and $0\le J_j\le1$, since $Y<0.13$. This is a convex perspective. On the vertical branch a positive middle score implies $Y_m>u_j(X_m-p_j)$, while the sloping roof gives $X_z+Y_z/2<b$. Consequently $\rho(X_z-p_j)\le2(X_m-p_j)$ by the defining threshold, so $Y_z/d_j(z)\ge\rho Y_m/d_j(m)$.

In the exceptional branch $l-X_z\ge Y_m>0$. The ratio $(X-p)/((1+X)/2-p)$ is nonincreasing in $p$ for $X<1$. An endpoint from an earlier pole or the original gate thus satisfies the curved guard at the present pole. The coordinate bounds on the midpoint give the same ratio increase as in the vertical case. Subtracting $u_j\ge0$ preserves multiplicative growth whenever the middle score is positive. Since $d_j\ge1/4$, $\rho^K\ge8$ pays a factor of two for the score even after changing denominators.

Induct on poles. Normalize the existing score $V$ to have upper bound one and a positive floor. At a newly added endpoint $J_j\ge(1/4)\epsilon^K$, because $d_j<1$. Take $c=\min(1,\epsilon^K/8)$ and replace $V$ by $\max(cV,J_j)$. On rows ending at earlier endpoints both components double; at new endpoints $J_j$ pays twice either component at the midpoint. Here the old-score assertion is needed for *all base midpoints*, including those whose tag was just added. For each such row use the always-present 00 lift of the same midpoint; changing its tag preserves the modular row. All scores depend only on its base. The maximum remains convex, measurable, bounded by one, and at least $c$ times the former positive floor. After finitely many steps the floor is still positive. The same convex patch transfer as in the checked integer theorem applies. **LEAN-CHECKED** for the scalar combination, vertical estimate and monotonicity of the guard. [Four algebraic lemmas](BufferedPoleUnion.lean)

## A finite area certificate

**COMPUTED.** Take $\rho=1.00001$, $K=10^6$ and $\epsilon=10^{-9}$. Bernoulli's inequality gives $\rho^K\ge11$. Partition $[1/2,l]$ into 128 equal intervals. For a midpoint $t$ choose $p=(1-t)/2$; process the poles in increasing order. On an interval $[a,r]$ use the upper bound $\rho(r-p)/((1+r)/2-p)$ for its normalized guard ratio. The surviving region between its linear floors and roofs is a rational polygon. Keep the full previously admitted part beyond $l$. The sum of the areas, with the lift factor $1/4$, both other full sheets, and the existing inner area floor, exceeds $0.2989424782$. An exact rational logarithm enclosure gives the stated coefficient. Run `python buffered_pole_union_referee.py` beside the [two-score checker](buffered_seam_referee.py). [128-interval checker](buffered_pole_union_referee.py)

**PROVED ON PAPER.** The choice of $p$ can be derived by taking $\rho=1$ formally as a design guide. At $p=(1-X)/2$ the curved threshold and the unclipped activation threshold are identical, and both equal $(l-X)(3X-1)/(2X)$. The finite certificate itself uses strict positive margins and a finite power.

**Next verification.** Formalize the induction on measurable gates and the 128-interval mass in Lean. In particular, check that higher-index scores double even at earlier endpoints, that the active endpoint pays for every older score at its midpoint, and that all row statements quantify over every base midpoint. The finite construction uses a constant cap independent of $N$; its size may make the start of the asymptotic bound very large.
