# Moving the old sum boundaries together

**PROVED ON PAPER, with exact computational geometry checks.** In the critical strip construction, move the bottom, divider and truncation level by the same real number $t$:

    A = 2/3+t,     B = 7/6+t,     c = 31/24+t,     |t| ≤ 1/32.

Keep the left upper slant at $2x+y>3/2+\varepsilon$, set $h=1/4$, and put $L=3-2c$ and $d=L-h$. The limiting area of the resulting one-score construction is

    Φ(t) = 7/24 − 3t²/2 + [2Lh log(L/h) − L²/2 − Lh + 3h²/2]/4.

**LEAN-CHECKED.** At $t=-1/64$, the integer theorem gives $r_3(N)\ge N 2^{-2.656742\sqrt{\log_2 N}}$ for every sufficiently large $N$. The exact coefficient lies strictly between 2.6567415489078 and 2.6567415489081. The limiting area exceeds 0.2943146140666598. Positive trims and finite score exponents approach this limit, and each fixed construction has grid-height cap $O(m^2)$ on an $m$-grid. [Integer theorem](ShiftedCutHeadline.lean) · [Constant bounds](ShiftedCutConstant.lean)

**Reproducing the integer theorem.** From a Lake project using Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run `bash /path/to/research/erdos-142/work/phase19_check_shifted_cut.sh`. This builds the required sources in an empty directory. The [scope check](../work/phase19_audit_claim.lean) expands the density and coefficient and constructs sets in $\{1,\ldots,N\}$ whose only ordinary midpoint triples are constant. The [fixed polygonal witness](ShiftedCutArea.lean) provides a second check at positive margins. Its [rational verifier](../work/phase19_shifted_area.py) computes the eight polygon areas.

## Row checks on the physical torus

**COMPUTED.** Write $s=x+y$. The old regions are $0<x,y<1, s<c$, with one of the following additional conditions.

1. $x>1/2, A<s<B$.
2. $x>1/2, y<1/2, B+\varepsilon <s$.
3. $x<1/2, y>1/2, B+\varepsilon <s, 3/2+\varepsilon <s+x$.

The new bases are $w=(1-a,1-b)$ with $a,b>0, \eta <n=L-a-b<h$. Their physical lifts are $(w+v)/2$. Retain $v=(1,0),(0,1)$ on the full strip. With $C=L+u, u,\beta >0$, also retain $v=(0,0)$ where $a<2d$ and $n(C-a/2)>(1+\beta )h(C-a)$.

The [independent row checker](../work/phase19_shifted_strip_referee.py), using the [old-height checks](../work/phase19_old_level_rows.py), rules out counterexamples over the entire real parameter box $|t|\le 1/32, 0<\varepsilon <1/120, 0<\eta <1/4$. It lets all three tags occur *throughout* the larger strip when it establishes the row geometry. The modulo-one equations use unrestricted integer carries. All 42 geometry counterexample systems and 25 old-height counterexample systems return UNSAT.

* An old point cannot coincide with a new lift, and two old endpoints cannot have a new middle. Two new endpoints at a new middle have the same tag and ordinary doubled-base midpoint.
* If a mixed row has new endpoint $e$, new middle $m$, and old endpoint $p$, then a one-bit endpoint satisfies $n_e>2n_m, b_e<2b_m, s_p>B$. A zero endpoint satisfies $a_m<a_e/2, s_p<B$.
* For every old row $x,z$ with middle $y$ and physical first-coordinate carry $k=x_1+z_1-2y_1$, the old levels obey $s_x+s_z\ge 2s_y$. Further, if the total carry vanishes and $|s_x-s_z|<\varepsilon$, the folded-square residual is nonnegative. Here the residual is the second difference of the squared folded first coordinate minus $(x_1-z_1)^2/2$; it becomes linear once the integer carry and the three half-box tags are fixed. These conditions are precisely the hypotheses used in the existing [old-height calculation](CriticalCutOldHeight.lean).

**PROVED ON PAPER.** The equality $A+B=2c-1+h$ puts a new middle just beyond reach of two old endpoints in the sum argument. The equality $B=c-h/2$ keeps one-bit mixed returns in the upper old pieces. Consequently the existing convex score $J(a,n)=n^k/(C-a)^{k-1}$ can be used without changing its quantitative comparison. For a one-bit return, writing $v=n_e-2n_m$ gives $2a_m-a_e\le L+v$. Thus

    n_e(C-a_m)-n_m(C-a_e) ≥ n_m u+v(C-a_m-n_m) ≥ n_m u.

For a retained zero endpoint the patch inequality and $a_m<a_e/2, n_m<h$ bound its root-score ratio below by $1+\beta$. The ratio on either branch for the actual score is at least $(u/C)[1+\min(\beta ,u/C)]^k$. Taking $k$ sufficiently large gives the required strict gain. The remaining bounded-height assembly is the [one-score construction](Critical-cut-optimum-for-the-two-score-family.md).

## Area and the best common shift

**PROVED ON PAPER.** Near the divider the old cross-section length in $x$ is exactly $1/2$ on either side. Below sum 1 the lower-old section has width $s-1/2$. Above $5/4$ the upper-old section has width $3-2s$. The old area derivative with respect to $t$ is consequently $L-(A-1/2)$. The two full one-bit sheets combined have area $(L^2-d^2)/4$, with derivative $-h$. The combined derivative equals $-3t$, and the combined area at $t=0$ is $7/24$.

The limiting zero patch lies between $h(L-a)/(L-a/2)$ and $\min(h,L-a)$ for $0<a<2d$. Integrating at $a=d$, and dividing by the Jacobian 4, gives $[2Lh\log(L/h)-L^2/2-Lh+3h^2/2]/4$. Bounded convergence justifies taking all positive trims to zero.

Differentiation gives

    Φ′(t) = −3t + (L-h)/2 − h log(L/h),
    Φ″(t) = −4 + 2h/L ≤ −44/17.

The [rational enclosure checker](../work/phase19_slide_optimum.py) brackets the unique optimum between $-0.015609$ and $-0.015608$ and shows its advantage over $t=-1/64$ is below $4.3\cdot 10^{-10}$. These checks use a positive-term rational series for the logarithm. For the fixed rational shift the gain over the previous $t=0$ limit exceeds 0.000347.

## Why changing the divider alone misses the gain

**PROVED ON PAPER.** Keep the original new strip and c fixed, and vary only the old bottom A and divider B in a neighborhood of $2/3,7/6$. For every $x$ near $13/24$, the lower old region contains a vertical interval of length $B-A$, and a planar admissible height restricts to a height on that interval. The [circle measure bound for admissible sets](Circle-and-planar-obstructions.md) therefore forces $B-A\le 1/2$. If $A+B<11/6$, take a lower old point with $x=13/24$, an upper-left old point with $x=3/8$, and sums just above $A,B$, respectively. Their coordinatewise sum $w$ has $w_1=11/12$, both coordinates below 1, and $19/12<w_1+w_2<11/6$. For sufficiently small positive trims their new one-bit lift is a middle. This contradicts the strict height inequality whenever every new site is assigned a larger height than both old endpoints. That ordering is part of the construction. The argument allows a different height ordering to evade this second constraint. Hence the zero-trim constraints force $A\ge 2/3+|B-7/6|$. Moving B has zero effect on old area near the divider, while increasing A costs $(A-2/3)/6+(A-2/3)^2/2$. Moving c and the top of the physical new strip at the same time avoids this obstruction.

**Replay.** Run the following with Python. The row verifier needs the `z3-solver` package; the area verifier uses the standard library.

    python work/phase19_shifted_strip_referee.py
    python work/phase19_slide_optimum.py
